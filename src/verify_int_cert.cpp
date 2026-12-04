// Independent zero-float C++17 verifier for C_91 exact integer certificates (data/c91_int_R*.bin).
// Uses ONLY exact 64-bit / 128-bit integer arithmetic (no float, no double, no cmath).

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <random>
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
    for (int r = ly - 1; r >= 0; r--)
        ny[r] = min({yv[r + 1] + (b != ((s.yt >> r) & 1)), yv[r] + 1, ny[r + 1] + 1});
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
    for (int r = lx - 1; r >= 0; r--)
        nx[r] = min({xv[r + 1] + (b != ((s.xt >> r) & 1)), xv[r] + 1, nx[r + 1] + 1});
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
    for (int r = ly - 1; r >= 0; r--)
        ny[r] = min({yv[r + 1] + (bx != ((s.yt >> r) & 1)), yv[r] + 1, ny[r + 1] + 1});
    int nx[MAXA + 1]; nx[lx] = xv[lx] + 1;
    for (int r = lx - 1; r >= 0; r--)
        nx[r] = min({xv[r + 1] + (by != ((s.xt >> r) & 1)), xv[r] + 1, nx[r + 1] + 1});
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
    if (argc < 2) { fprintf(stderr, "Usage: %s <c91_int_R*.bin>\n", argv[0]); return 1; }
    ifstream in(argv[1], ios::binary);
    if (!in) { perror("open"); return 1; }

    int32_t R = 0;
    int64_t QV = 0, PV = 0, QH = 0, eps_bit = 0;
    in.read((char*)&R, sizeof(int32_t));
    in.read((char*)&QV, sizeof(int64_t));
    in.read((char*)&PV, sizeof(int64_t));
    in.read((char*)&QH, sizeof(int64_t));
    in.read((char*)&eps_bit, sizeof(int64_t));
    if (!in || R <= 0 || QV <= 0 || QH <= 0 || QV != QH || eps_bit < 0) {
        fprintf(stderr, "FAIL: invalid certificate header\n");
        return 1;
    }

    vector<AState> st(R);
    vector<uint8_t> act(R);
    vector<array<int32_t, 4>> nxt(R);
    vector<array<uint8_t, 4>> sym(R);
    vector<array<int8_t, 4>> cost(R);
    vector<int64_t> Vi(R), Hi(R);

    for (int i = 0; i < R; i++) {
        uint64_t pk = 0;
        in.read((char*)&pk, sizeof(uint64_t));
        in.read((char*)&act[i], sizeof(uint8_t));
        in.read((char*)nxt[i].data(), 4 * sizeof(int32_t));
        in.read((char*)sym[i].data(), 4 * sizeof(uint8_t));
        in.read((char*)cost[i].data(), 4 * sizeof(int8_t));
        in.read((char*)&Vi[i], sizeof(int64_t));
        in.read((char*)&Hi[i], sizeof(int64_t));
        st[i] = unpack_astate(pk);
    }
    if (!in || in.peek() != EOF) {
        fprintf(stderr, "FAIL: file length mismatch\n");
        return 1;
    }
    in.close();

    if (st[0].lx != 0 || st[0].ly != 0) {
        fprintf(stderr, "FAIL: state 0 is not empty initial state\n");
        return 1;
    }

    int bad_len = 0, bad_act = 0, bad_nxt = 0, bad_sym = 0, bad_cost = 0, bad_dom = 0, bad_bell = 0, bad_drift = 0;
    int64_t vmin = Vi[0], vmax = Vi[0], hmax = llabs(Hi[0]);

    for (int i = 0; i < R; i++) {
        if (st[i].lx > 5 || st[i].ly > 5) bad_len++;
        vmin = min(vmin, Vi[i]); vmax = max(vmax, Vi[i]);
        hmax = max(hmax, llabs(Hi[i]));
        if (act[i] > 2) { bad_act++; continue; }
        int nout = (act[i] == 0) ? 4 : 2;
        __int128 delta = (act[i] == 0) ? 0 : (act[i] == 1 ? 1 : -1);
        __int128 sum_cV = 0, sum_H = 0;
        for (int k = 0; k < nout; k++) {
            int32_t ni = nxt[i][k];
            uint8_t sg = sym[i][k];
            if (ni < 0 || ni >= R) { bad_nxt++; continue; }
            if (sg >= 4) { bad_sym++; continue; }
            auto [ns, c] = (act[i] == 0) ? step_both_raw(st[i], k >> 1, k & 1) :
                           (act[i] == 1 ? step_x_raw(st[i], k) : step_y_raw(st[i], k));
            if (c != cost[i][k]) bad_cost++;
            if (!dominates_direct(apply_sym(st[ni], sg), ns)) bad_dom++;
            sum_cV += (__int128)c * (__int128)QV + (__int128)Vi[ni];
            __int128 sig = (sg & 2) ? -1 : 1;
            sum_H += delta * (__int128)QH + sig * (__int128)Hi[ni];
        }
        if (act[i] == 0) {
            if (sum_cV - 4 * (__int128)Vi[i] > 4 * (__int128)PV) bad_bell++;
            __int128 hd = sum_H - 4 * (__int128)Hi[i];
            if (hd < 0) hd = -hd;
            if (hd > 8 * (__int128)eps_bit) bad_drift++;
        } else {
            if (sum_cV - 2 * (__int128)Vi[i] > (__int128)PV) bad_bell++;
            __int128 hd = sum_H - 2 * (__int128)Hi[i];
            if (hd < 0) hd = -hd;
            if (hd > 2 * (__int128)eps_bit) bad_drift++;
        }
    }

    __int128 total_num = (__int128)PV + 2 * (__int128)eps_bit;
    bool beats_r2024 = (total_num * (__int128)1000000 < (__int128)315514 * (__int128)QV);

    // Exact 2-sheeted execution soundness check against Wagner-Fischer edit distance (150 trials, n=400)
    mt19937_64 rng(20261204);
    int n = 400, trials = 150, viol = 0;
    for (int ti = 0; ti < trials; ti++) {
        vector<uint8_t> X(n + 200), Y(n + 200);
        for (auto &b : X) b = rng() & 1;
        for (auto &b : Y) b = rng() & 1;
        int cur = 0, cur_g = 0, ix = 0, iy = 0, tot_c = 0;
        while (ix + iy < 2 * n) {
            int a = act[cur], sw = (cur_g >> 1) & 1, fl = cur_g & 1;
            if (a == 0 && ix + iy + 2 <= 2 * n) {
                int rbx = X[ix++], rby = Y[iy++];
                int k = (((sw ? rby : rbx) ^ fl) << 1) | ((sw ? rbx : rby) ^ fl);
                tot_c += cost[cur][k];
                cur_g ^= sym[cur][k];
                cur = nxt[cur][k];
            } else if ((a == 1 && !sw) || (a == 2 && sw) || (a == 0)) {
                int rbx = X[ix++];
                if (a == 0) {
                    tot_c += 1;
                } else {
                    int cb = rbx ^ fl;
                    tot_c += cost[cur][cb];
                    cur_g ^= sym[cur][cb];
                    cur = nxt[cur][cb];
                }
            } else {
                int rby = Y[iy++];
                int cb = rby ^ fl;
                tot_c += cost[cur][cb];
                cur_g ^= sym[cur][cb];
                cur = nxt[cur][cb];
            }
        }
        int up = tot_c + abs(ix - n) + abs(iy - n);
        vector<uint8_t> Xn(X.begin(), X.begin() + n), Yn(Y.begin(), Y.begin() + n);
        if (up < exact_edit_dist(Xn, Yn)) viol++;
    }

    bool ok = (bad_len == 0 && bad_act == 0 && bad_nxt == 0 && bad_sym == 0 &&
               bad_cost == 0 && bad_dom == 0 && bad_bell == 0 && bad_drift == 0 &&
               beats_r2024 && viol == 0);
    printf("%s [zero-float C++17 verifier]: %s\n", ok ? "PASS" : "FAIL", argv[1]);
    printf("  R=%d, Q=%lld, P_V=%lld, eps_bit=%lld, total=%lld/%lld\n",
           R, (long long)QV, (long long)PV, (long long)eps_bit, (long long)total_num, (long long)QV);
    printf("  V_range=[%lld, %lld], H_max=%lld\n", (long long)vmin, (long long)vmax, (long long)hmax);
    printf("  bad: len=%d act=%d nxt=%d sym=%d cost=%d dom=%d bell=%d drift=%d\n",
           bad_len, bad_act, bad_nxt, bad_sym, bad_cost, bad_dom, bad_bell, bad_drift);
    printf("  beats_r2024=%s, MC_exact_soundness(%dx n=%d): viol=%d\n",
           beats_r2024 ? "YES" : "NO", trials, n, viol);
    return ok ? 0 : 1;
}
