#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

static constexpr int MAXA = 12;

struct AState {
    uint8_t lx, ly;
    int8_t dx[MAXA];
    int8_t dy[MAXA];
    uint16_t xt, yt;
};

static AState unpack_astate(uint64_t pk) {
    AState s{};
    s.ly = (uint8_t)(pk & 0xF);
    s.lx = (uint8_t)((pk >> 4) & 0xF);
    uint64_t k = pk >> 8;
    s.yt = (uint16_t)(k & ((1ULL << s.ly) - 1)); k >>= s.ly;
    s.xt = (uint16_t)(k & ((1ULL << s.lx) - 1)); k >>= s.lx;
    for (int r = s.ly - 1; r >= 0; r--) { s.dy[r] = (int8_t)(k % 3) - 1; k /= 3; }
    for (int r = s.lx - 1; r >= 0; r--) { s.dx[r] = (int8_t)(k % 3) - 1; k /= 3; }
    return s;
}

static AState apply_sym(const AState &s, int g) {
    AState r{};
    if (g & 2) {
        r.lx = s.ly; r.ly = s.lx;
        for (int i = 0; i < r.lx; i++) r.dx[i] = s.dy[i];
        for (int i = 0; i < r.ly; i++) r.dy[i] = s.dx[i];
        r.xt = s.yt; r.yt = s.xt;
    } else r = s;
    if (g & 1) {
        r.xt ^= (uint16_t)((1u << r.lx) - 1);
        r.yt ^= (uint16_t)((1u << r.ly) - 1);
    }
    return r;
}

static bool dominates_direct(const AState &a, const AState &b) {
    if (a.lx > b.lx || a.ly > b.ly) return false;
    uint16_t mx = (uint16_t)((1u << a.lx) - 1);
    uint16_t my = (uint16_t)((1u << a.ly) - 1);
    if ((b.xt & mx) != a.xt) return false;
    if ((b.yt & my) != a.yt) return false;
    int xa = 0, xb = 0;
    for (int r = 0; r < b.lx; r++) {
        xa += (r < a.lx ? a.dx[r] : 1);
        xb += b.dx[r];
        if (xa < xb) return false;
    }
    int ya = 0, yb = 0;
    for (int r = 0; r < b.ly; r++) {
        ya += (r < a.ly ? a.dy[r] : 1);
        yb += b.dy[r];
        if (ya < yb) return false;
    }
    return true;
}

static pair<AState, int> step_x_raw(const AState &s, int b) {
    int ly = s.ly; int yv[MAXA + 1]; yv[0] = 0;
    for (int r = 0; r < ly; r++) yv[r + 1] = yv[r] + s.dy[r];
    int ny[MAXA + 1]; ny[ly] = yv[ly] + 1;
    for (int r = ly - 1; r >= 0; r--) ny[r] = min({yv[r + 1] + (b != ((s.yt >> r) & 1)), yv[r] + 1, ny[r + 1] + 1});
    int cost = ny[0];
    AState ns{}; ns.ly = (uint8_t)ly;
    for (int r = 0; r < ly; r++) ns.dy[r] = (int8_t)(ny[r + 1] - ny[r]);
    ns.yt = s.yt;
    int nlx = min((int)s.lx + 1, MAXA); ns.lx = (uint8_t)nlx;
    ns.dx[0] = (int8_t)(-cost);
    for (int r = 1; r < nlx; r++) ns.dx[r] = s.dx[r - 1];
    ns.xt = (uint16_t)(((s.xt << 1) | (uint16_t)b) & ((1u << nlx) - 1));
    return {ns, cost};
}

static pair<AState, int> step_y_raw(const AState &s, int b) {
    int lx = s.lx; int xv[MAXA + 1]; xv[0] = 0;
    for (int r = 0; r < lx; r++) xv[r + 1] = xv[r] + s.dx[r];
    int nx[MAXA + 1]; nx[lx] = xv[lx] + 1;
    for (int r = lx - 1; r >= 0; r--) nx[r] = min({xv[r + 1] + (b != ((s.xt >> r) & 1)), xv[r] + 1, nx[r + 1] + 1});
    int cost = nx[0];
    AState ns{}; ns.lx = (uint8_t)lx;
    for (int r = 0; r < lx; r++) ns.dx[r] = (int8_t)(nx[r + 1] - nx[r]);
    ns.xt = s.xt;
    int nly = min((int)s.ly + 1, MAXA); ns.ly = (uint8_t)nly;
    ns.dy[0] = (int8_t)(-cost);
    for (int r = 1; r < nly; r++) ns.dy[r] = s.dy[r - 1];
    ns.yt = (uint16_t)(((s.yt << 1) | (uint16_t)b) & ((1u << nly) - 1));
    return {ns, cost};
}

static pair<AState, int> step_both_raw(const AState &s, int bx, int by) {
    int lx = s.lx, ly = s.ly; int xv[MAXA + 1], yv[MAXA + 1]; xv[0] = 0; yv[0] = 0;
    for (int r = 0; r < lx; r++) xv[r + 1] = xv[r] + s.dx[r];
    for (int r = 0; r < ly; r++) yv[r + 1] = yv[r] + s.dy[r];
    int ny[MAXA + 1]; ny[ly] = yv[ly] + 1;
    for (int r = ly - 1; r >= 0; r--) ny[r] = min({yv[r + 1] + (bx != ((s.yt >> r) & 1)), yv[r] + 1, ny[r + 1] + 1});
    int nx[MAXA + 1]; nx[lx] = xv[lx] + 1;
    for (int r = lx - 1; r >= 0; r--) nx[r] = min({xv[r + 1] + (by != ((s.xt >> r) & 1)), xv[r] + 1, nx[r + 1] + 1});
    int corner = min({(bx != by) ? 1 : 0, ny[0] + 1, nx[0] + 1});
    AState ns{};
    int nlx = min(lx + 1, MAXA), nly = min(ly + 1, MAXA);
    ns.lx = (uint8_t)nlx; ns.dx[0] = (int8_t)(nx[0] - corner);
    for (int r = 1; r < nlx; r++) ns.dx[r] = (int8_t)(nx[r] - nx[r - 1]);
    ns.xt = (uint16_t)(((s.xt << 1) | (uint16_t)bx) & ((1u << nlx) - 1));
    ns.ly = (uint8_t)nly; ns.dy[0] = (int8_t)(ny[0] - corner);
    for (int r = 1; r < nly; r++) ns.dy[r] = (int8_t)(ny[r] - ny[r - 1]);
    ns.yt = (uint16_t)(((s.yt << 1) | (uint16_t)by) & ((1u << nly) - 1));
    return {ns, corner};
}

static int exact_edit_dist(const vector<uint8_t> &x, const vector<uint8_t> &y) {
    int n = (int)x.size(), m = (int)y.size();
    vector<int> prev(m + 1), cur(m + 1);
    iota(prev.begin(), prev.end(), 0);
    for (int i = 1; i <= n; i++) {
        cur[0] = i;
        for (int j = 1; j <= m; j++)
            cur[j] = min({prev[j - 1] + (x[i - 1] != y[j - 1]), prev[j] + 1, cur[j - 1] + 1});
        swap(prev, cur);
    }
    return prev[m];
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <cert.bin> [out_int_cert.bin]\n", argv[0]); return 1; }
    ifstream in(argv[1], ios::binary);
    if (!in) { perror("open"); return 1; }
    int32_t R = 0;
    in.read((char*)&R, sizeof(int32_t));

    vector<uint64_t> pk(R);
    vector<AState> st(R);
    vector<uint8_t> act(R), ss(R);
    vector<array<int32_t, 4>> nxt(R);
    vector<array<uint8_t, 4>> sym(R);
    vector<array<int8_t, 4>> cost(R);
    vector<double> RV(R), RH(R);

    for (int i = 0; i < R; i++) {
        in.read((char*)&pk[i], sizeof(uint64_t));
        in.read((char*)&act[i], sizeof(uint8_t));
        in.read((char*)&ss[i], sizeof(uint8_t));
        in.read((char*)nxt[i].data(), 4 * sizeof(int32_t));
        in.read((char*)sym[i].data(), 4 * sizeof(uint8_t));
        in.read((char*)cost[i].data(), 4 * sizeof(int8_t));
        in.read((char*)&RV[i], sizeof(double));
        in.read((char*)&RH[i], sizeof(double));
        st[i] = unpack_astate(pk[i]);
    }
    in.close();

    // 1. Solve EXACT 2-sheeted antisymmetric drift corrector H WITHOUT clamping self_sym to 0!
    // Equation: H(s) = delta(act(s)) + E_k[ swapSign(sym[s][k]) * H(nxt[s][k]) ]
    fill(RH.begin(), RH.end(), 0.0);
    vector<double> RHnew(R, 0.0);
    for (int it = 0; it < 4000; it++) {
        double mdiff = 0.0;
        for (int i = 0; i < R; i++) {
            double rhs = 0.0;
            if (act[i] == 0) {
                for (int k = 0; k < 4; k++) rhs += 0.25 * ((sym[i][k] & 2) ? -1.0 : 1.0) * RH[nxt[i][k]];
            } else {
                rhs = (act[i] == 1) ? 1.0 : -1.0;
                for (int k = 0; k < 2; k++) rhs += 0.5 * ((sym[i][k] & 2) ? -1.0 : 1.0) * RH[nxt[i][k]];
            }
            RHnew[i] = 0.5 * RH[i] + 0.5 * rhs;
            mdiff = max(mdiff, fabs(RHnew[i] - RH[i]));
        }
        RH.swap(RHnew);
        if (mdiff < 1e-14) break;
    }

    // 2. Integerize BOTH V (scale QV = 10^8) and H (scale QH = 10^8) and verify EXACT 64-bit integer inequalities!
    const int64_t QV = 100000000LL; // 10^8
    const int64_t QH = 100000000LL; // 10^8
    vector<int64_t> Vi(R), Hi(R);
    int64_t vmin = (1LL << 60), vmax = -(1LL << 60), hmax = 0;
    for (int i = 0; i < R; i++) {
        Vi[i] = llround(RV[i] * (double)QV);
        Hi[i] = llround(RH[i] * (double)QH);
        vmin = min(vmin, Vi[i]); vmax = max(vmax, Vi[i]);
        hmax = max(hmax, llabs(Hi[i]));
    }

    // Verify 100% EXACT integer transitions, dominance, Bellman V, and drift H!
    int dom_bad = 0, cost_bad = 0;
    int64_t max_pv_num = -(1LL << 60); // ceiling of P_V so that Q_V * E[c] + E[V'] - V <= (P_V / 2) * bits
    int64_t max_h_num_b = 0, max_h_num_xy = 0;

    for (int i = 0; i < R; i++) {
        int nout = (act[i] == 0) ? 4 : 2;
        int64_t sum_cV = 0;
        int64_t sum_H = 0;
        int64_t delta = (act[i] == 0) ? 0 : (act[i] == 1 ? 1 : -1);
        for (int k = 0; k < nout; k++) {
            auto [ns, c] = (act[i] == 0) ? step_both_raw(st[i], k >> 1, k & 1) :
                           (act[i] == 1 ? step_x_raw(st[i], k) : step_y_raw(st[i], k));
            if (c != cost[i][k]) cost_bad++;
            // Check exact direct dominance WITHOUT even stripping ns!
            if (!dominates_direct(apply_sym(st[nxt[i][k]], sym[i][k]), ns)) dom_bad++;
            sum_cV += (int64_t)c * QV + Vi[nxt[i][k]];
            int64_t sig = (sym[i][k] & 2) ? -1 : 1;
            sum_H += delta * QH + sig * Hi[nxt[i][k]];
        }
        // Bellman V:
        // If act == 0 (4 outcomes, 2 bits): need sum_cV - 4*Vi[i] <= 4 * P_V  => P_V >= ceil((sum_cV - 4*Vi[i]) / 4)
        // If act != 0 (2 outcomes, 1 bit):  need sum_cV - 2*Vi[i] <= P_V      => P_V >= sum_cV - 2*Vi[i]
        int64_t req_pv;
        if (act[i] == 0) {
            int64_t diff = sum_cV - 4 * Vi[i];
            req_pv = (diff >= 0) ? ((diff + 3) / 4) : (diff / 4);
        } else {
            req_pv = sum_cV - 2 * Vi[i];
        }
        if (req_pv > max_pv_num) max_pv_num = req_pv;

        // Drift H:
        // If act == 0 (4 outcomes, 2 bits): |sum_H - 4*Hi[i]| <= 4 * eps_H_both
        // If act != 0 (2 outcomes, 1 bit):  |sum_H - 2*Hi[i]| <= 2 * eps_H_xy
        int64_t hdiff = llabs(sum_H - (int64_t)nout * Hi[i]);
        if (act[i] == 0) max_h_num_b = max(max_h_num_b, hdiff);
        else max_h_num_xy = max(max_h_num_xy, hdiff);
    }

    // Effective drift overhead per 2 bits (1 pair):
    // For act == 0 (2 bits): |E[M' - M]| <= max_h_num_b / 4  => per bit <= max_h_num_b / 8
    // For act != 0 (1 bit):  |E[M' - M]| <= max_h_num_xy / 2 => per bit <= max_h_num_xy / 2
    // Integer per-bit bound eps_bit so |sum_H - nout*Hi[i]| <= nout * bits * eps_bit:
    //   for act == 0 (nout=4, bits=2): need max_h_num_b <= 8 * eps_bit
    //   for act != 0 (nout=2, bits=1): need max_h_num_xy <= 2 * eps_bit
    int64_t eps_bit = max((max_h_num_b + 7) / 8, (max_h_num_xy + 1) / 2);
    // Exact certified asymptotic upper bound = max_pv_num / QV + (2 * eps_bit) / QH!
    // Since QV == QH == 10^8, exact certified rational is (max_pv_num + 2 * eps_bit) / 10^8!
    int64_t total_num = max_pv_num + 2 * eps_bit;
    printf("[%s] R=%d, dom_bad=%d, cost_bad=%d\n", argv[1], R, dom_bad, cost_bad);
    printf("   V: P_V=%lld / %lld = %.10f (V_range=[%lld, %lld])\n",
           (long long)max_pv_num, (long long)QV, (double)max_pv_num / QV, (long long)vmin, (long long)vmax);
    printf("   H: max_h_b=%lld, max_h_xy=%lld => eps_bit=%lld (H_max=%lld = %.4f)\n",
           (long long)max_h_num_b, (long long)max_h_num_xy, (long long)eps_bit, (long long)hmax, (double)hmax / QH);
    printf("   CERTIFIED EXACT RATIONAL BOUND: %lld / %lld = %.10f (margin vs 0.315514: -%.6f)\n",
           (long long)total_num, (long long)QV, (double)total_num / QV, 0.315514 - (double)total_num / QV);

    // 3. Direct Monte Carlo execution of the 2-sheeted certificate on real random strings!
    mt19937_64 rng(2026);
    int n = 400, trials = 150, viol = 0;
    double s_auto = 0, s_drift = 0;
    for (int ti = 0; ti < trials; ti++) {
        vector<uint8_t> X(n + 200), Y(n + 200);
        for (auto &b : X) b = rng() & 1;
        for (auto &b : Y) b = rng() & 1;
        int cur = 0, cur_g = 0; // cur_g in 0..3: current unquotiented state is apply_sym(st[cur], cur_g)
        int ix = 0, iy = 0, tot_c = 0;
        while (ix + iy < 2 * n) {
            int a = act[cur];
            // Compose symmetry cur_g (bit 1 = swap, bit 0 = flip):
            // Applying cur_g to canonical state means:
            //   if cur_g & 2 (swapped): canonical X-step is real Y-step, canonical Y-step is real X-step!
            //   if cur_g & 1 (flipped): canonical bit b is real bit (b ^ 1)!
            int sw = (cur_g >> 1) & 1;
            int fl = cur_g & 1;
            if (a == 0 && ix + iy + 2 <= 2 * n) {
                int rbx = X[ix++], rby = Y[iy++];
                int cbx = (sw ? rby : rbx) ^ fl;
                int cby = (sw ? rbx : rby) ^ fl;
                int k = (cbx << 1) | cby;
                tot_c += cost[cur][k];
                int sg = sym[cur][k];
                cur = nxt[cur][k];
                // New symmetry: apply_sym(apply_sym(tgt, sg), cur_g) = apply_sym(tgt, sg ^ cur_g)
                // (Since G = Z_2 x Z_2 is Abelian, flip and swap commute!)
                cur_g ^= sg;
            } else if ((a == 1 && !sw) || (a == 2 && sw) || (a == 0)) {
                // Real X-step!
                int rbx = X[ix++];
                if (a == 0) {
                    // Remaining budget 1: trivial cost +1
                    tot_c += 1;
                } else {
                    int cb = rbx ^ fl;
                    tot_c += cost[cur][cb];
                    int sg = sym[cur][cb];
                    cur = nxt[cur][cb];
                    cur_g ^= sg;
                }
            } else {
                // Real Y-step!
                int rby = Y[iy++];
                int cb = rby ^ fl;
                tot_c += cost[cur][cb];
                int sg = sym[cur][cb];
                cur = nxt[cur][cb];
                cur_g ^= sg;
            }
        }
        int up = tot_c + abs(ix - n) + abs(iy - n);
        vector<uint8_t> Xn(X.begin(), X.begin() + n), Yn(Y.begin(), Y.begin() + n);
        if (up < exact_edit_dist(Xn, Yn)) viol++;
        s_auto += (double)tot_c / n;
        s_drift += (double)abs(ix - iy) / n;
    }
    printf("   MC 2-Sheet Execution Check (n=%d, %d trials): viol=%d, mean_auto=%.5f, mean_drift=%.5f\n",
           n, trials, viol, s_auto / trials, s_drift / trials);

    if (argc >= 3 && dom_bad == 0 && cost_bad == 0 && viol == 0) {
        ofstream out(argv[2], ios::binary);
        out.write((char*)&R, sizeof(int32_t));
        out.write((char*)&QV, sizeof(int64_t));
        out.write((char*)&max_pv_num, sizeof(int64_t));
        out.write((char*)&QH, sizeof(int64_t));
        out.write((char*)&eps_bit, sizeof(int64_t));
        for (int i = 0; i < R; i++) {
            out.write((char*)&pk[i], sizeof(uint64_t));
            out.write((char*)&act[i], sizeof(uint8_t));
            out.write((char*)nxt[i].data(), 4 * sizeof(int32_t));
            out.write((char*)sym[i].data(), 4 * sizeof(uint8_t));
            out.write((char*)cost[i].data(), 4 * sizeof(int8_t));
            out.write((char*)&Vi[i], sizeof(int64_t));
            out.write((char*)&Hi[i], sizeof(int64_t));
        }
        out.close();
        printf("   Wrote exact integer certificate to %s\n", argv[2]);
    }
    return (dom_bad == 0 && cost_bad == 0 && viol == 0) ? 0 : 1;
}
