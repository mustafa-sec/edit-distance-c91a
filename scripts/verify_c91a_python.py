#!/usr/bin/env python3
"""
Standalone, zero-float pure-Python stdlib verifier for C_91 integer certificates
(data/c91_int_R*.bin) and Lean 4.36.0 theorem parameter cross-check.

Checks:
  1. Exact binary header and state bounds (lx, ly <= 5, exact initial state 0).
  2. Exact Wagner-Fischer L-frontier step, cost equality, and direct dominance
     under 4-fold symmetry (bit-flip + X <-> Y swap) for every state and outcome.
  3. Exact arbitrary-precision integer Bellman V inequality.
  4. Exact arbitrary-precision integer 2-sheeted antisymmetric drift H inequality.
  5. Exact integer cross-multiplication beating [R2024] (315514 / 1000000).
  6. Deterministic exact-Levenshtein execution soundness check on synthetic strings.
  7. Tamper/negative control checks proving mutations are rejected.
  8. Optional cross-check against Lean generated Cert.lean constants.
"""

import argparse
import re
import struct
import sys


def unpack_astate(pk: int):
    ly = pk & 0xF
    lx = (pk >> 4) & 0xF
    k = pk >> 8
    yt = k & ((1 << ly) - 1)
    k >>= ly
    xt = k & ((1 << lx) - 1)
    k >>= lx
    dy = [0] * ly
    for r in range(ly - 1, -1, -1):
        dy[r] = (k % 3) - 1
        k //= 3
    dx = [0] * lx
    for r in range(lx - 1, -1, -1):
        dx[r] = (k % 3) - 1
        k //= 3
    if k != 0:
        raise ValueError(f"Non-zero high bits in pk={pk}: remaining={k}")
    return (lx, ly, dx, dy, xt, yt)


def apply_sym(st, g: int):
    lx, ly, dx, dy, xt, yt = st
    if g & 2:
        lx, ly = ly, lx
        dx, dy = list(dy), list(dx)
        xt, yt = yt, xt
    else:
        dx, dy = list(dx), list(dy)
    if g & 1:
        xt ^= (1 << lx) - 1
        yt ^= (1 << ly) - 1
    return (lx, ly, dx, dy, xt, yt)


def dominates_direct(a, b) -> bool:
    alx, aly, adx, ady, axt, ayt = a
    blx, bly, bdx, bdy, bxt, byt = b
    if alx > blx or aly > bly:
        return False
    if (bxt & ((1 << alx) - 1)) != axt:
        return False
    if (byt & ((1 << aly) - 1)) != ayt:
        return False
    xa = 0
    xb = 0
    for r in range(blx):
        xa += adx[r] if r < alx else 1
        xb += bdx[r]
        if xa < xb:
            return False
    ya = 0
    yb = 0
    for r in range(bly):
        ya += ady[r] if r < aly else 1
        yb += bdy[r]
        if ya < yb:
            return False
    return True


def step_x_raw(st, b: int):
    lx, ly, dx, dy, xt, yt = st
    yv = [0] * (ly + 1)
    for r in range(ly):
        yv[r + 1] = yv[r] + dy[r]
    ny = [0] * (ly + 1)
    ny[ly] = yv[ly] + 1
    for r in range(ly - 1, -1, -1):
        sub_c = 0 if b == ((yt >> r) & 1) else 1
        ny[r] = min(yv[r + 1] + sub_c, yv[r] + 1, ny[r + 1] + 1)
    cost = ny[0]
    ndy = [ny[r + 1] - ny[r] for r in range(ly)]
    nlx = lx + 1
    ndx = [-cost] + dx
    nxt_bits = (xt << 1) | b
    return (nlx, ly, ndx, ndy, nxt_bits, yt), cost


def step_y_raw(st, b: int):
    lx, ly, dx, dy, xt, yt = st
    xv = [0] * (lx + 1)
    for r in range(lx):
        xv[r + 1] = xv[r] + dx[r]
    nx = [0] * (lx + 1)
    nx[lx] = xv[lx] + 1
    for r in range(lx - 1, -1, -1):
        sub_c = 0 if b == ((xt >> r) & 1) else 1
        nx[r] = min(xv[r + 1] + sub_c, xv[r] + 1, nx[r + 1] + 1)
    cost = nx[0]
    ndx = [nx[r + 1] - nx[r] for r in range(lx)]
    nly = ly + 1
    ndy = [-cost] + dy
    nyt_bits = (yt << 1) | b
    return (lx, nly, ndx, ndy, xt, nyt_bits), cost


def step_both_raw(st, bx: int, by: int):
    lx, ly, dx, dy, xt, yt = st
    xv = [0] * (lx + 1)
    for r in range(lx):
        xv[r + 1] = xv[r] + dx[r]
    yv = [0] * (ly + 1)
    for r in range(ly):
        yv[r + 1] = yv[r] + dy[r]
    ny = [0] * (ly + 1)
    ny[ly] = yv[ly] + 1
    for r in range(ly - 1, -1, -1):
        sub_c = 0 if bx == ((yt >> r) & 1) else 1
        ny[r] = min(yv[r + 1] + sub_c, yv[r] + 1, ny[r + 1] + 1)
    nx = [0] * (lx + 1)
    nx[lx] = xv[lx] + 1
    for r in range(lx - 1, -1, -1):
        sub_c = 0 if by == ((xt >> r) & 1) else 1
        nx[r] = min(xv[r + 1] + sub_c, xv[r] + 1, nx[r + 1] + 1)
    corner = min(0 if bx == by else 1, ny[0] + 1, nx[0] + 1)
    nlx = lx + 1
    nly = ly + 1
    ndx = [nx[0] - corner] + [nx[r] - nx[r - 1] for r in range(1, nlx)]
    ndy = [ny[0] - corner] + [ny[r] - ny[r - 1] for r in range(1, nly)]
    nxt_bits = (xt << 1) | bx
    nyt_bits = (yt << 1) | by
    return (nlx, nly, ndx, ndy, nxt_bits, nyt_bits), corner


def exact_edit_dist(xs, ys) -> int:
    m = len(ys)
    prev = list(range(m + 1))
    for i, bx in enumerate(xs, 1):
        cur = [i] + [0] * m
        for j, by in enumerate(ys, 1):
            cur[j] = min(prev[j - 1] + (0 if bx == by else 1), prev[j] + 1, cur[j - 1] + 1)
        prev = cur
    return prev[m]


def load_cert(path: str):
    with open(path, "rb") as f:
        blob = f.read()
    hdr_fmt = "<iqqqq"
    hdr_sz = struct.calcsize(hdr_fmt)
    if len(blob) < hdr_sz:
        raise ValueError("File too short for header")
    R, QV, PV, QH, eps_bit = struct.unpack_from(hdr_fmt, blob, 0)
    rec_fmt = "<QB4i4B4bqq"
    rec_sz = struct.calcsize(rec_fmt)
    expected_sz = hdr_sz + R * rec_sz
    if len(blob) != expected_sz:
        raise ValueError(f"Size mismatch: got {len(blob)}, expected {expected_sz}")
    records = []
    off = hdr_sz
    for _ in range(R):
        tup = struct.unpack_from(rec_fmt, blob, off)
        off += rec_sz
        pk = tup[0]
        act = tup[1]
        nxt = list(tup[2:6])
        sym = list(tup[6:10])
        cost = list(tup[10:14])
        vi = tup[14]
        hi = tup[15]
        records.append((pk, act, nxt, sym, cost, vi, hi))
    return R, QV, PV, QH, eps_bit, records


def verify_cert(R, QV, PV, QH, eps_bit, records, strict_r2024=True):
    assert R > 0 and QV > 0 and QH > 0 and QV == QH, "Invalid header scales"
    assert eps_bit >= 0, "Negative eps_bit"
    states = [unpack_astate(rec[0]) for rec in records]

    # State 0 must be empty initial state (lx = 0, ly = 0)
    if states[0][0] != 0 or states[0][1] != 0:
        raise ValueError(f"State 0 is not empty initial state: {states[0]}")

    for i, (lx, ly, dx, dy, xt, yt) in enumerate(states):
        if lx > 5 or ly > 5:
            raise ValueError(f"State {i} exceeds arm length 5: lx={lx}, ly={ly}")
        for d in dx + dy:
            if d not in (-1, 0, 1):
                raise ValueError(f"State {i} invalid diff {d}")

    vmin = records[0][5]
    vmax = records[0][5]
    hmax = abs(records[0][6])

    for i, (pk, act, nxt, sym, cost, vi, hi) in enumerate(records):
        if vi < vmin:
            vmin = vi
        if vi > vmax:
            vmax = vi
        if abs(hi) > hmax:
            hmax = abs(hi)
        if act not in (0, 1, 2):
            raise ValueError(f"State {i}: invalid act {act}")
        nout = 4 if act == 0 else 2
        delta = 0 if act == 0 else (1 if act == 1 else -1)
        sum_cv = 0
        sum_h = 0
        for k in range(nout):
            ni = nxt[k]
            sg = sym[k]
            ck = cost[k]
            if not (0 <= ni < R):
                raise ValueError(f"State {i} k={k}: nxt {ni} out of range [0, {R})")
            if not (0 <= sg < 4):
                raise ValueError(f"State {i} k={k}: sym {sg} out of range")
            if act == 0:
                ns, c_exact = step_both_raw(states[i], k >> 1, k & 1)
            elif act == 1:
                ns, c_exact = step_x_raw(states[i], k)
            else:
                ns, c_exact = step_y_raw(states[i], k)
            if ck != c_exact:
                raise ValueError(f"State {i} k={k}: cost {ck} != exact {c_exact}")
            tgt = apply_sym(states[ni], sg)
            if not dominates_direct(tgt, ns):
                raise ValueError(f"State {i} k={k}: dominance failure")
            sum_cv += ck * QV + records[ni][5]
            sig = -1 if (sg & 2) else 1
            sum_h += delta * QH + sig * records[ni][6]

        if act == 0:
            if sum_cv - 4 * vi > 4 * PV:
                raise ValueError(f"State {i}: Bellman BOTH failed: {sum_cv - 4 * vi} > {4 * PV}")
            if abs(sum_h - 4 * hi) > 8 * eps_bit:
                raise ValueError(f"State {i}: Drift BOTH failed: |{sum_h - 4 * hi}| > {8 * eps_bit}")
        else:
            if sum_cv - 2 * vi > PV:
                raise ValueError(f"State {i}: Bellman XY failed: {sum_cv - 2 * vi} > {PV}")
            if abs(sum_h - 2 * hi) > 2 * eps_bit:
                raise ValueError(f"State {i}: Drift XY failed: |{sum_h - 2 * hi}| > {2 * eps_bit}")

    total_num = PV + 2 * eps_bit
    if strict_r2024:
        # Strict integer cross-multiplication: total_num / QV < 315514 / 1000000
        if not (total_num * 1000000 < 315514 * QV):
            raise ValueError(f"Bound {total_num}/{QV} does not strictly beat 315514/1000000")

    return {
        "R": R,
        "QV": QV,
        "PV": PV,
        "QH": QH,
        "eps_bit": eps_bit,
        "total_num": total_num,
        "vmin": vmin,
        "vmax": vmax,
        "hmax": hmax,
    }


def deterministic_execution_soundness_check(records, n=64, trials=25):
    # Pure integer LCG (zero floats!) testing 2-sheeted execution vs exact Wagner-Fischer
    seed = 20261204
    for _ in range(trials):
        X = []
        Y = []
        for _ in range(n + 64):
            seed = (seed * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            X.append((seed >> 63) & 1)
            seed = (seed * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            Y.append((seed >> 63) & 1)
        cur = 0
        cur_g = 0
        ix = 0
        iy = 0
        tot_c = 0
        while ix + iy < 2 * n:
            _, act, nxt, sym, cost, _, _ = records[cur]
            sw = (cur_g >> 1) & 1
            fl = cur_g & 1
            if act == 0 and ix + iy + 2 <= 2 * n:
                rbx = X[ix]
                rby = Y[iy]
                ix += 1
                iy += 1
                cbx = (rby if sw else rbx) ^ fl
                cby = (rbx if sw else rby) ^ fl
                k = (cbx << 1) | cby
                tot_c += cost[k]
                cur_g ^= sym[k]
                cur = nxt[k]
            elif (act == 1 and not sw) or (act == 2 and sw) or (act == 0):
                rbx = X[ix]
                ix += 1
                if act == 0:
                    tot_c += 1
                else:
                    cb = rbx ^ fl
                    tot_c += cost[cb]
                    cur_g ^= sym[cb]
                    cur = nxt[cb]
            else:
                rby = Y[iy]
                iy += 1
                cb = rby ^ fl
                tot_c += cost[cb]
                cur_g ^= sym[cb]
                cur = nxt[cb]
        up = tot_c + abs(ix - n) + abs(iy - n)
        ex = exact_edit_dist(X[:n], Y[:n])
        if up < ex:
            raise ValueError(f"Execution soundness violation: up={up} < exact={ex}")


def run_tamper_tests(R, QV, PV, QH, eps_bit, records):
    # 1. Tamper cost on state 0
    bad = list(records)
    pk, act, nxt, sym, cost, vi, hi = bad[0]
    bad_cost = list(cost)
    bad_cost[0] -= 1
    bad[0] = (pk, act, nxt, sym, bad_cost, vi, hi)
    try:
        verify_cert(R, QV, PV, QH, eps_bit, bad)
        raise AssertionError("Tampered cost was not rejected!")
    except ValueError:
        pass

    # 2. Tamper PV downward by 1 (must break at least one tight state)
    try:
        verify_cert(R, QV, PV - 1, QH, eps_bit, records)
        raise AssertionError("Tight PV - 1 was not rejected!")
    except ValueError:
        pass

    # 3. Tamper H on state 0 by +1000
    bad2 = list(records)
    pk, act, nxt, sym, cost, vi, hi = bad2[0]
    bad2[0] = (pk, act, nxt, sym, cost, vi, hi + 1000)
    try:
        verify_cert(R, QV, PV, QH, eps_bit, bad2)
        raise AssertionError("Tampered H was not rejected!")
    except ValueError:
        pass


def cross_check_lean(meta, lean_file: str):
    with open(lean_file, "r", encoding="utf-8") as f:
        src = f.read()
    expected = {
        "CERT_R": meta["R"],
        "CERT_Q": meta["QV"],
        "CERT_PV": meta["PV"],
        "CERT_EPS_H": meta["eps_bit"],
        "CERT_V_MIN": meta["vmin"],
        "CERT_V_MAX": meta["vmax"],
        "CERT_H_MAX": meta["hmax"],
    }
    for name, val in expected.items():
        m = re.search(rf"\bdef\s+{name}\s*:\s*(?:Nat|Int)\s*:=\s*(-?\d+)", src)
        if not m:
            raise ValueError(f"Could not find `def {name}` in {lean_file}")
        got = int(m.group(1))
        if got != val:
            raise ValueError(f"Lean mismatch for {name}: file has {got}, cert has {val}")


def main():
    ap = argparse.ArgumentParser(description="Zero-float pure-Python C_91 certificate verifier")
    ap.add_argument("cert_bin", help="Path to data/c91_int_R*.bin")
    ap.add_argument("--check-lean", default=None, help="Optional Lean Cert/Spec file to cross-check constants")
    args = ap.parse_args()

    R, QV, PV, QH, eps_bit, records = load_cert(args.cert_bin)
    meta = verify_cert(R, QV, PV, QH, eps_bit, records, strict_r2024=True)
    deterministic_execution_soundness_check(records)
    run_tamper_tests(R, QV, PV, QH, eps_bit, records)
    if args.check_lean:
        cross_check_lean(meta, args.check_lean)

    total = meta["total_num"]
    # Format exact decimal without using float!
    q_digits = len(str(QV)) - 1
    assert QV == 10 ** q_digits, "Expected power-of-10 denominator for decimal formatting"
    int_part = total // QV
    frac_part = str(total % QV).rjust(q_digits, "0")
    r2024_scaled = 315514 * (QV // 1000000)
    margin = r2024_scaled - total
    m_int = margin // QV
    m_frac = str(margin % QV).rjust(q_digits, "0")

    print(f"PASS [zero-float Python verifier]: {args.cert_bin}")
    print(f"  R          = {meta['R']}")
    print(f"  QV = QH    = {meta['QV']}")
    print(f"  P_V        = {meta['PV']}")
    print(f"  eps_bit    = {meta['eps_bit']}")
    print(f"  V range    = [{meta['vmin']}, {meta['vmax']}]")
    print(f"  H max abs  = {meta['hmax']}")
    print(f"  EXACT C_91 <= {total} / {QV} = {int_part}.{frac_part}")
    print(f"  Margin below [R2024] (0.315514): -{m_int}.{m_frac}")
    print(f"  Execution check (25x n=64): 0 violations, tamper controls: 3/3 rejected")
    if args.check_lean:
        print(f"  Lean constant cross-check ({args.check_lean}): PASS")


if __name__ == "__main__":
    main()
