#!/usr/bin/env python3
"""
Emit standalone Pure Lean 4.36.0 (`Init`-only) certificate modules from a verified
integer certificate binary (`data/c91_int_R*.bin`), using 2-constructor `B16`,
pre-unpacked `ArmV`, and unboxed-scalar `RowV` (< 2^31 per field) for ~50x faster
Pure Lean kernel reduction:
  - lean/C91a/Spec.lean
  - lean/C91a/Data00.lean .. Data{K-1}.lean
  - lean/C91a/Data.lean
  - lean/C91a/Check00.lean .. Check{K-1}.lean
  - lean/C91a/Cert.lean
  - lean/C91a.lean
"""

import argparse
import glob
import os
import struct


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
    assert k == 0, f"bad pk {pk}"
    return lx, ly, dx, dy, xt, yt


def arm_vals(l: int, diffs):
    assert 0 <= l <= 5
    v = [10]
    for r in range(5):
        d = diffs[r] if r < l else 1
        assert d in (-1, 0, 1)
        v.append(v[-1] + d)
    return v[1:]  # v1..v5


def load_cert(path: str):
    with open(path, "rb") as f:
        blob = f.read()
    hdr_fmt = "<iqqqq"
    hdr_sz = struct.calcsize(hdr_fmt)
    R, QV, PV, QH, eps_bit = struct.unpack_from(hdr_fmt, blob, 0)
    assert QV == QH and QV > 0 and R > 0 and R <= 65536
    rec_fmt = "<QB4i4B4bqq"
    rec_sz = struct.calcsize(rec_fmt)
    assert len(blob) == hdr_sz + R * rec_sz
    recs = []
    off = hdr_sz
    for _ in range(R):
        t = struct.unpack_from(rec_fmt, blob, off)
        off += rec_sz
        recs.append((t[0], t[1], list(t[2:6]), list(t[6:10]), list(t[10:14]), t[14], t[15]))
    return R, QV, PV, QH, eps_bit, recs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_bin", help="Path to data/c91_int_R*.bin")
    ap.add_argument("--lean-dir", default="lean", help="Path to Lean project root")
    args = ap.parse_args()

    R, Q, PV, QH, eps_bit, recs = load_cert(args.cert_bin)
    assert Q == QH and Q == 100000000

    vmin = min(r[5] for r in recs)
    vmax = max(r[5] for r in recs)
    hmax = max(abs(r[6]) for r in recs)
    vspan = vmax - vmin
    assert vspan < (1 << 29), f"vspan {vspan} >= 2^29"
    assert 2 * hmax < (1 << 31), f"2*hmax {2*hmax} >= 2^31"

    total_num = PV + 2 * eps_bit
    target_q = 1000000
    target_p = (total_num * target_q) // Q + 1
    assert total_num * target_q < target_p * Q
    assert target_p < 315514, f"target_p={target_p} does not beat 315514!"

    # Format every state as unboxed-scalar RowV constructor expression
    row_exprs = []
    for i, (pk, act, nxt, sym, cost, vi, hi) in enumerate(recs):
        lx, ly, dx, dy, xt, yt = unpack_astate(pk)
        if i == 0:
            assert lx == 0 and ly == 0 and xt == 0 and yt == 0
        vx = arm_vals(lx, dx)
        vy = arm_vals(ly, dy)
        voff = vi - vmin
        hoff = hi + hmax
        assert 0 <= voff <= vspan
        assert 0 <= hoff <= 2 * hmax
        nout = 4 if act == 0 else 2
        c = [cost[k] + 1 if k < nout else 0 for k in range(4)]
        g = [sym[k] if k < nout else 0 for k in range(4)]
        n = [nxt[k] if k < nout else 0 for k in range(4)]
        for k in range(nout):
            assert c[k] in (0, 1, 2)
            assert 0 <= g[k] < 4
            assert 0 <= n[k] < R
        cg = (
            c[0] + (c[1] << 2) + (c[2] << 4) + (c[3] << 6)
            + (g[0] << 8) + (g[1] << 10) + (g[2] << 12) + (g[3] << 14)
        )
        ax_s = f"(.mk {lx} {vx[0]} {vx[1]} {vx[2]} {vx[3]} {vx[4]} {xt})"
        ay_s = f"(.mk {ly} {vy[0]} {vy[1]} {vy[2]} {vy[3]} {vy[4]} {yt})"
        row_exprs.append(f"(.mk {ax_s} {ay_s} {voff} {hoff} {act} {cg} {n[0]} {n[1]} {n[2]} {n[3]})")

    n_blocks = (R + 4095) // 4096
    assert 1 <= n_blocks <= 16

    c91_dir = os.path.join(args.lean_dir, "C91a")
    os.makedirs(c91_dir, exist_ok=True)

    for pat in ["Data[0-9][0-9].lean", "Check[0-9][0-9].lean"]:
        for old in glob.glob(os.path.join(c91_dir, pat)):
            os.remove(old)

    # 1. C91a/Spec.lean
    spec_src = f"""/-
  C91a/Spec.lean: Exact integer parameters of the certified C_91 automaton
  (generated from {os.path.basename(args.cert_bin)}).
-/

namespace C91a

def CERT_R : Nat := {R}
def CERT_Q : Nat := {Q}
def CERT_PV : Nat := {PV}
def CERT_EPS_H : Nat := {eps_bit}
def CERT_V_MIN : Int := {vmin}
def CERT_V_MAX : Int := {vmax}
def CERT_H_MAX : Int := {hmax}
def CERT_V_SPAN : Nat := {vspan}
def CERT_H_MAX_NAT : Nat := {hmax}
def CERT_TOTAL_NUM : Nat := {total_num}
def CERT_TARGET_P : Nat := {target_p}
def CERT_TARGET_Q : Nat := {target_q}
def CERT_R2024_P : Nat := 315514
def CERT_R2024_Q : Nat := 1000000

end C91a
"""
    with open(os.path.join(c91_dir, "Spec.lean"), "w", encoding="utf-8") as f:
        f.write(spec_src)

    # 2. C91a/Data00.lean .. Data{n_blocks-1}.lean
    for blk in range(n_blocks):
        lines = [
            f"/- C91a/Data{blk:02d}.lean: Unboxed-scalar 4,096-state block {blk} (indices {blk*4096}..{blk*4096+4095}). -/",
            "",
            "import C91a.Table",
            "",
            f"namespace C91a.Data{blk:02d}",
            "",
        ]
        for sub in range(16):
            for lf in range(16):
                base = blk * 4096 + sub * 256 + lf * 16
                vs = [row_exprs[base + k] if base + k < R else ".nil" for k in range(16)]
                lines.append(f"def l_{sub}_{lf} : B16 RowV := .mk " + " ".join(vs))
            lines.append(
                f"def n_{sub} : Sub256 := .mk " + " ".join(f"l_{sub}_{lf}" for lf in range(16))
            )
        lines.append(
            f"def block : Block4K := .mk " + " ".join(f"n_{sub}" for sub in range(16))
        )
        lines.append("")
        lines.append(f"end C91a.Data{blk:02d}")
        lines.append("")
        with open(os.path.join(c91_dir, f"Data{blk:02d}.lean"), "w", encoding="utf-8") as f:
            f.write("\n".join(lines))

    # 3. C91a/Data.lean
    data_lines = [
        "/- C91a/Data.lean: Unified 64K-slot table over all certificate blocks. -/",
        "",
        "import C91a.Table",
    ]
    for blk in range(n_blocks):
        data_lines.append(f"import C91a.Data{blk:02d}")
    data_lines += [
        "",
        "namespace C91a",
        "",
    ]
    slots = [f"Data{b:02d}.block" if b < n_blocks else ".nil" for b in range(16)]
    data_lines.append("def rowTable : Table64K := .mk " + " ".join(slots))
    data_lines.append("")
    data_lines.append("def rowAt (i : Nat) : RowV := get64K rowTable i")
    data_lines.append("")
    data_lines.append("end C91a")
    data_lines.append("")
    with open(os.path.join(c91_dir, "Data.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(data_lines))

    # 4. C91a/Check00.lean .. Check{n_blocks-1}.lean
    for blk in range(n_blocks):
        clines = [
            f"/- C91a/Check{blk:02d}.lean: Pure kernel `Eq.refl true` certificate shard {blk} (indices {blk*4096}..{blk*4096+4095}). -/",
            "",
            "import C91a.Checker",
            "",
            f"namespace C91a.Check{blk:02d}",
            "",
        ]
        for sub in range(16):
            base = blk * 4096 + sub * 256
            if base >= R:
                clines.append(
                    f"theorem sub_{sub}_ok (i : Nat) (hlo : {base} ≤ i) (_hhi : i < {base + 256}) : checkIdx i (rowAt i) = true := by"
                )
                clines.append("  unfold checkIdx")
                clines.append("  have hge : Nat.ble CERT_R i = true := Nat.ble_eq.mpr (by unfold CERT_R; omega)")
                clines.append("  simp [hge]")
                clines.append("")
                continue
            for q in range(4):
                qbase = base + q * 64
                clines.append(
                    f"private theorem q_{sub}_{q} : checkQuad64 checkIdx Data{blk:02d}.l_{sub}_{4*q} Data{blk:02d}.l_{sub}_{4*q+1} Data{blk:02d}.l_{sub}_{4*q+2} Data{blk:02d}.l_{sub}_{4*q+3} {qbase} = true := Eq.refl true"
                )
            ls = " ".join(f"Data{blk:02d}.l_{sub}_{lf}" for lf in range(16))
            clines.append(
                f"theorem sub_{sub}_ok (i : Nat) (hlo : {base} ≤ i) (hhi : i < {base + 256}) : checkIdx i (rowAt i) = true := by"
            )
            clines.append(
                f"  exact table64K_of_sub256 checkIdx rowTable {blk} {sub} (by decide) (by decide) (sub256_of_quads checkIdx {ls} {base} q_{sub}_0 q_{sub}_1 q_{sub}_2 q_{sub}_3) i hlo hhi"
            )
            clines.append("")

        clines.append(
            f"theorem block_ok (i : Nat) (hlo : {blk * 4096} ≤ i) (hhi : i < {blk * 4096 + 4096}) : checkIdx i (rowAt i) = true := by"
        )
        clines.append(f"  apply block4K_of_subs checkIdx rowTable {blk} _ i hlo hhi")
        clines.append("  intro sub hsub j hjlo hjhi")
        clines.append("  match sub with")
        for sub in range(16):
            clines.append(f"  | {sub} => exact sub_{sub}_ok j hjlo hjhi")
        clines.append("  | s + 16 => omega")
        clines.append("")
        clines.append(f"end C91a.Check{blk:02d}")
        clines.append("")
        with open(os.path.join(c91_dir, f"Check{blk:02d}.lean"), "w", encoding="utf-8") as f:
            f.write("\n".join(clines))

    # 5. C91a/Cert.lean
    cert_lines = [
        "/-",
        f"  C91a/Cert.lean: Assembly of all {n_blocks} verified certificate shards ({R} states)",
        f"  into `c91aAuto : CertAuto`, certifying the C_91 upper bound",
        f"  {total_num} / {Q} < {target_p} / {target_q} < 315514 / 1000000 ([R2024]).",
        "-/",
        "",
        "import C91a.Checker",
    ]
    for blk in range(n_blocks):
        cert_lines.append(f"import C91a.Check{blk:02d}")
    cert_lines += [
        "",
        "namespace C91a",
        "",
        "theorem all_checkIdx_ok (i : Nat) (hi : i < CERT_R) : checkIdx i (rowAt i) = true := by",
        "  have hq : i / 4096 < " + str(n_blocks) + " := by unfold CERT_R at hi; omega",
        "  have hdm := Nat.div_add_mod i 4096",
        "  have hmod : i % 4096 < 4096 := Nat.mod_lt i (by omega)",
        "  match hblk : i / 4096 with",
    ]
    for blk in range(n_blocks):
        cert_lines.append(f"  | {blk} => exact Check{blk:02d}.block_ok i (by omega) (by omega)")
    cert_lines += [
        f"  | b + {n_blocks} => omega",
        "",
        "theorem all_rows_ok (i : Nat) (hi : i < CERT_R) : checkRow (rowAt i) = true := by",
        "  have h := all_checkIdx_ok i hi",
        "  unfold checkIdx at h",
        "  have hlt : Nat.ble CERT_R i = false := by",
        "    cases hb : Nat.ble CERT_R i with",
        "    | false => rfl",
        "    | true => have := Nat.ble_eq.mp hb; omega",
        "  simpa [hlt] using h",
        "",
        "/-- Concrete certified `CertAuto` instance backed by all verified states. -/",
        "def c91aAuto : CertAuto := mkCertAuto all_rows_ok",
        "",
        "/-- **Certified Finite-`n` Upper Bound (`C_91`)**:",
        "    Explicit, unconditional finite-`n` inequality for EVERY `n : Nat`. -/",
        "theorem c91a_finite_n_record (n : Nat) :",
        "    CERT_Q * sumEd n ≤",
        "      CERT_TOTAL_NUM * n * 4 ^ n + errConst c91aAuto * (Nat.sqrt (2 * n) + 1) * 4 ^ n := by",
        "  exact master_finite_n_bound c91aAuto n",
        "",
        "/-- **Certified Asymptotic Upper Bound on `C_91`**:",
        f"    There exists an explicit `N0 > 0` such that for ALL `n ≥ N0`,",
        f"      `{target_q} * sumEd n < {target_p} * n * 4^n`,",
        f"    proving `e_n / n < {target_p}/{target_q} = {target_p / target_q:.6f}` (hence `C_91 < {target_p / target_q:.6f}`). -/",
        "theorem c91a_strict_upper_bound :",
        "    ∃ N0 : Nat, 0 < N0 ∧ ∀ n, N0 ≤ n → CERT_TARGET_Q * sumEd n < CERT_TARGET_P * n * 4 ^ n := by",
        "  exact strict_asymptotic_bound c91aAuto CERT_TARGET_P CERT_TARGET_Q (by decide)",
        "",
        "/-- **Strict Margin Over Prior Upper Bound `[R2024]` (`0.315514`)** (zero-axiom arithmetic). -/",
        "theorem beats_r2024_record :",
        "    CERT_TOTAL_NUM * CERT_R2024_Q < CERT_R2024_P * CERT_Q ∧",
        "    CERT_TARGET_P * CERT_R2024_Q < CERT_R2024_P * CERT_TARGET_Q := by",
        "  decide",
        "",
        "end C91a",
        "",
    ]
    with open(os.path.join(c91_dir, "Cert.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(cert_lines))

    # 6. lean/C91a.lean
    root_src = """/-
  C91a.lean: Root module for the standalone Pure Lean 4.36.0 (`Init`-only)
  certification of the upper bound on the binary edit-distance constant `C_91`.
-/

import C91a.EditDist
import C91a.LFrontier
import C91a.Bellman
import C91a.Table
import C91a.Spec
import C91a.Data
import C91a.Checker
import C91a.Cert
"""
    with open(os.path.join(args.lean_dir, "C91a.lean"), "w", encoding="utf-8") as f:
        f.write(root_src)

    print(f"Emitted v5 unboxed-scalar Lean modules for R={R} ({n_blocks} blocks):")
    print(f"  Exact bound : {total_num} / {Q} = {total_num / Q:.8f}")
    print(f"  Strict target: {target_p} / {target_q} = {target_p / target_q:.6f} (< 0.315514)")


if __name__ == "__main__":
    main()
