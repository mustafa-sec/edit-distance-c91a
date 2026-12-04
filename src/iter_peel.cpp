#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <queue>
#include <random>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

static constexpr int MAXA = 12;

struct AState {
    uint8_t lx, ly;
    int8_t dx[MAXA];
    int8_t dy[MAXA];
    uint16_t xt, yt;
};

static inline void strip_plus1(AState &s) {
    while (s.lx > 0 && s.dx[s.lx - 1] == 1) s.lx--;
    while (s.ly > 0 && s.dy[s.ly - 1] == 1) s.ly--;
    s.xt &= (uint16_t)((1u << s.lx) - 1);
    s.yt &= (uint16_t)((1u << s.ly) - 1);
}

static inline void prune_state(AState &s, int D, int max_sum, int max_gap) {
    if (s.lx > D) s.lx = (uint8_t)D;
    if (s.ly > D) s.ly = (uint8_t)D;
    strip_plus1(s);
    if (max_gap >= 0) {
        int xv[MAXA + 1], yv[MAXA + 1];
        xv[0] = 0; yv[0] = 0;
        int minv = 0;
        for (int r = 0; r < s.lx; r++) { xv[r + 1] = xv[r] + s.dx[r]; minv = min(minv, xv[r + 1]); }
        for (int r = 0; r < s.ly; r++) { yv[r + 1] = yv[r] + s.dy[r]; minv = min(minv, yv[r + 1]); }
        while (s.lx > 0 && xv[s.lx] > minv + max_gap) s.lx--;
        while (s.ly > 0 && yv[s.ly] > minv + max_gap) s.ly--;
        strip_plus1(s);
    }
    while ((int)s.lx + (int)s.ly > max_sum) {
        int xe = 0, ye = 0;
        for (int r = 0; r < s.lx; r++) xe += s.dx[r];
        for (int r = 0; r < s.ly; r++) ye += s.dy[r];
        if (s.lx == 0) s.ly--;
        else if (s.ly == 0) s.lx--;
        else if (xe > ye) s.lx--;
        else if (ye > xe) s.ly--;
        else if (s.lx > s.ly) s.lx--;
        else if (s.ly > s.lx) s.ly--;
        else { s.lx--; s.ly--; }
        strip_plus1(s);
    }
}

static inline uint64_t pack_astate(const AState &s) {
    uint64_t k = 0;
    for (int r = 0; r < s.lx; r++) k = k * 3 + (uint64_t)(s.dx[r] + 1);
    for (int r = 0; r < s.ly; r++) k = k * 3 + (uint64_t)(s.dy[r] + 1);
    k = (k << s.lx) | (uint64_t)s.xt;
    k = (k << s.ly) | (uint64_t)s.yt;
    return (k << 8) | ((uint64_t)s.lx << 4) | (uint64_t)s.ly;
}

static inline AState apply_sym(const AState &s, int g) {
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

static inline tuple<uint64_t, uint8_t, bool> canon_full(const AState &s, AState *out = nullptr) {
    AState c[4]; uint64_t k[4];
    for (int g = 0; g < 4; g++) { c[g] = apply_sym(s, g); k[g] = pack_astate(c[g]); }
    int best = 0;
    for (int g = 1; g < 4; g++) if (k[g] < k[best]) best = g;
    if (out) *out = c[best];
    return {k[best], (uint8_t)best, (k[0] == k[2] || k[0] == k[3])};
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

struct Trans {
    int32_t b_nxt[4]; int8_t b_cost[4];
    int32_t x_nxt[2]; int8_t x_cost[2];
    int32_t y_nxt[2]; int8_t y_cost[2];
};

static pair<double, double> solve_pi_parallel(
    const vector<Trans> &tr, const vector<uint8_t> &self_sym,
    vector<uint8_t> &pol, vector<double> &V, int nt, int max_outer = 45)
{
    int N = (int)tr.size();
    vector<double> Vnew(N, 0.0);
    double gamma = 0.305, g_lo = 0, g_hi = 1;
    for (int outer = 0; outer < max_outer; outer++) {
        atomic<int> changed{0};
        vector<thread> ths;
        for (int tid = 0; tid < nt; tid++) {
            int l = (int)((int64_t)N * tid / nt), r = (int)((int64_t)N * (tid + 1) / nt);
            ths.emplace_back([&, l, r]() {
                int lc = 0;
                for (int i = l; i < r; i++) {
                    const auto &t = tr[i];
                    double rb = 0.25*((t.b_cost[0]+V[t.b_nxt[0]])+(t.b_cost[1]+V[t.b_nxt[1]])+(t.b_cost[2]+V[t.b_nxt[2]])+(t.b_cost[3]+V[t.b_nxt[3]]));
                    double bv = rb - gamma; uint8_t ba = 0;
                    if (!self_sym[i]) {
                        double rx = 0.5*((t.x_cost[0]+V[t.x_nxt[0]])+(t.x_cost[1]+V[t.x_nxt[1]]));
                        double ry = 0.5*((t.y_cost[0]+V[t.y_nxt[0]])+(t.y_cost[1]+V[t.y_nxt[1]]));
                        if (rx - 0.5*gamma < bv - 1e-13) { bv = rx - 0.5*gamma; ba = 1; }
                        if (ry - 0.5*gamma < bv - 1e-13) { bv = ry - 0.5*gamma; ba = 2; }
                    }
                    if (ba != pol[i]) { pol[i] = ba; lc++; }
                }
                changed += lc;
            });
        }
        for (auto &th : ths) th.join();

        int eval_it = (outer < 4) ? 120 : 280;
        for (int it = 0; it < eval_it; it++) {
            vector<double> tlo(nt, 1e9), thi(nt, -1e9); ths.clear();
            for (int tid = 0; tid < nt; tid++) {
                int l = (int)((int64_t)N * tid / nt), r = (int)((int64_t)N * (tid + 1) / nt);
                ths.emplace_back([&, tid, l, r]() {
                    double lo = 1e9, hi = -1e9;
                    for (int i = l; i < r; i++) {
                        const auto &t = tr[i]; double val;
                        if (pol[i] == 0) val = 0.5*V[i] + 0.125*((t.b_cost[0]+V[t.b_nxt[0]])+(t.b_cost[1]+V[t.b_nxt[1]])+(t.b_cost[2]+V[t.b_nxt[2]])+(t.b_cost[3]+V[t.b_nxt[3]]));
                        else if (pol[i] == 1) val = 0.5*((t.x_cost[0]+V[t.x_nxt[0]])+(t.x_cost[1]+V[t.x_nxt[1]]));
                        else val = 0.5*((t.y_cost[0]+V[t.y_nxt[0]])+(t.y_cost[1]+V[t.y_nxt[1]]));
                        double d = val - V[i];
                        if (d < lo) lo = d;
                        if (d > hi) hi = d;
                        Vnew[i] = val;
                    }
                    tlo[tid] = lo; thi[tid] = hi;
                });
            }
            for (auto &th : ths) th.join();
            double rlo = *min_element(tlo.begin(), tlo.end()), rhi = *max_element(thi.begin(), thi.end());
            double base = Vnew[0];
            for (int i = 0; i < N; i++) V[i] = Vnew[i] - base;
            gamma = rlo + rhi;
            if (rhi - rlo < 1e-12) break;
        }
        double blo = 1e9, bhi = -1e9;
        for (int i = 0; i < N; i++) {
            const auto &t = tr[i]; double rhs, len;
            if (pol[i] == 0) { rhs = 0.25*((t.b_cost[0]+V[t.b_nxt[0]])+(t.b_cost[1]+V[t.b_nxt[1]])+(t.b_cost[2]+V[t.b_nxt[2]])+(t.b_cost[3]+V[t.b_nxt[3]])); len = 1.0; }
            else if (pol[i] == 1) { rhs = 0.5*((t.x_cost[0]+V[t.x_nxt[0]])+(t.x_cost[1]+V[t.x_nxt[1]])); len = 0.5; }
            else { rhs = 0.5*((t.y_cost[0]+V[t.y_nxt[0]])+(t.y_cost[1]+V[t.y_nxt[1]])); len = 0.5; }
            double ge = (rhs - V[i]) / len;
            if (ge < blo) blo = ge;
            if (ge > bhi) bhi = ge;
        }
        g_lo = blo; g_hi = bhi;
        if (changed == 0 && bhi - blo < 1e-10) break;
    }
    return {g_lo, g_hi};
}

static vector<double> compute_pi(const vector<Trans> &tr, const vector<uint8_t> &pol, const vector<int32_t> &rq) {
    int N = (int)tr.size();
    vector<double> pi(N, 0.0), pi_next(N, 0.0);
    for (int u : rq) pi[u] = 1.0 / (double)rq.size();
    for (int it = 0; it < 400; it++) {
        fill(pi_next.begin(), pi_next.end(), 0.0);
        for (int u : rq) {
            double p = pi[u]; if (p == 0.0) continue;
            const auto &t = tr[u];
            if (pol[u] == 0) { pi_next[u] += 0.5*p; for (int k=0;k<4;k++) pi_next[t.b_nxt[k]] += 0.125*p; }
            else if (pol[u] == 1) { for (int k=0;k<2;k++) pi_next[t.x_nxt[k]] += 0.5*p; }
            else { for (int k=0;k<2;k++) pi_next[t.y_nxt[k]] += 0.5*p; }
        }
        swap(pi, pi_next);
    }
    return pi;
}

static vector<int32_t> get_reachable(const vector<Trans> &tr, const vector<uint8_t> &pol) {
    int N = (int)tr.size();
    vector<uint8_t> vis(N, 0);
    vector<int32_t> q = {0}; vis[0] = 1;
    for (size_t qi = 0; qi < q.size(); qi++) {
        int u = q[qi]; const auto &t = tr[u];
        if (pol[u] == 0) { for (int k=0;k<4;k++) if (!vis[t.b_nxt[k]]) { vis[t.b_nxt[k]]=1; q.push_back(t.b_nxt[k]); } }
        else if (pol[u] == 1) { for (int k=0;k<2;k++) if (!vis[t.x_nxt[k]]) { vis[t.x_nxt[k]]=1; q.push_back(t.x_nxt[k]); } }
        else { for (int k=0;k<2;k++) if (!vis[t.y_nxt[k]]) { vis[t.y_nxt[k]]=1; q.push_back(t.y_nxt[k]); } }
    }
    return q;
}

static void dump_cert(
    const string &fn,
    const vector<AState> &reps,
    const vector<Trans> &tr,
    const vector<uint8_t> &ss,
    const vector<uint8_t> &pol,
    const vector<double> &V_in)
{
    auto rq = get_reachable(tr, pol);
    int R = (int)rq.size();
    vector<int32_t> cid(reps.size(), -1);
    for (int i = 0; i < R; i++) cid[rq[i]] = i;

    vector<uint64_t> out_pk(R);
    vector<uint8_t> out_act(R), out_ss(R);
    vector<array<int32_t, 4>> out_nxt(R);
    vector<array<uint8_t, 4>> out_sym(R);
    vector<array<int8_t, 4>> out_cost(R);
    vector<double> RV(R, 0.0), RH(R, 0.0);
    int dom_bad = 0;
    for (int i = 0; i < R; i++) {
        int u = rq[i];
        AState s = reps[u];
        out_pk[i] = pack_astate(s);
        out_act[i] = pol[u];
        out_ss[i] = ss[u];
        RV[i] = V_in[u];
        int nout = (out_act[i] == 0) ? 4 : 2;
        for (int k = 0; k < nout; k++) {
            int tgt_u = (out_act[i] == 0) ? tr[u].b_nxt[k] : (out_act[i] == 1 ? tr[u].x_nxt[k] : tr[u].y_nxt[k]);
            int tgt_i = cid[tgt_u];
            AState tgt_s = reps[tgt_u];
            auto [ns, c] = (out_act[i] == 0) ? step_both_raw(s, k >> 1, k & 1) :
                           (out_act[i] == 1 ? step_x_raw(s, k) : step_y_raw(s, k));
            strip_plus1(ns);
            int found_g = -1;
            for (int g = 0; g < 4; g++) {
                if (dominates_direct(apply_sym(tgt_s, g), ns)) { found_g = g; break; }
            }
            if (found_g < 0) dom_bad++;
            out_nxt[i][k] = tgt_i;
            out_sym[i][k] = (uint8_t)(found_g < 0 ? 0 : found_g);
            out_cost[i][k] = (int8_t)c;
        }
    }
    // Polish V to 1e-14
    vector<double> RVnew(R, 0.0);
    for (int it = 0; it < 2000; it++) {
        double rlo = 1e9, rhi = -1e9;
        for (int i = 0; i < R; i++) {
            double val;
            if (out_act[i] == 0) {
                double rhs = 0.25*((out_cost[i][0]+RV[out_nxt[i][0]])+(out_cost[i][1]+RV[out_nxt[i][1]])+
                                   (out_cost[i][2]+RV[out_nxt[i][2]])+(out_cost[i][3]+RV[out_nxt[i][3]]));
                val = 0.5*RV[i] + 0.5*rhs;
            } else {
                val = 0.5*((out_cost[i][0]+RV[out_nxt[i][0]])+(out_cost[i][1]+RV[out_nxt[i][1]]));
            }
            double d = val - RV[i];
            if (d < rlo) rlo = d;
            if (d > rhi) rhi = d;
            RVnew[i] = val;
        }
        double base = RVnew[0];
        for (int i = 0; i < R; i++) RV[i] = RVnew[i] - base;
        if (rhi - rlo < 1e-14) break;
    }
    double v_lo = 1e9, v_hi = -1e9, v_min = 1e9, v_max = -1e9;
    for (int i = 0; i < R; i++) {
        v_min = min(v_min, RV[i]); v_max = max(v_max, RV[i]);
        double rhs, len;
        if (out_act[i] == 0) {
            rhs = 0.25*((out_cost[i][0]+RV[out_nxt[i][0]])+(out_cost[i][1]+RV[out_nxt[i][1]])+
                        (out_cost[i][2]+RV[out_nxt[i][2]])+(out_cost[i][3]+RV[out_nxt[i][3]]));
            len = 1.0;
        } else {
            rhs = 0.5*((out_cost[i][0]+RV[out_nxt[i][0]])+(out_cost[i][1]+RV[out_nxt[i][1]]));
            len = 0.5;
        }
        double ge = (rhs - RV[i]) / len;
        v_lo = min(v_lo, ge); v_hi = max(v_hi, ge);
    }

    // Polish antisymmetric drift corrector H to 1e-14
    vector<double> RHnew(R, 0.0);
    for (int it = 0; it < 2500; it++) {
        double mres = 0.0;
        for (int i = 0; i < R; i++) {
            if (out_ss[i]) { RHnew[i] = 0.0; continue; }
            double rhs = 0.0;
            if (out_act[i] == 0) {
                for (int k = 0; k < 4; k++) rhs += 0.25 * ((out_sym[i][k] & 2) ? -1.0 : 1.0) * RH[out_nxt[i][k]];
            } else {
                rhs = (out_act[i] == 1) ? 1.0 : -1.0;
                for (int k = 0; k < 2; k++) rhs += 0.5 * ((out_sym[i][k] & 2) ? -1.0 : 1.0) * RH[out_nxt[i][k]];
            }
            RHnew[i] = 0.5 * RH[i] + 0.5 * rhs;
            mres = max(mres, fabs(RHnew[i] - RH[i]));
        }
        RH.swap(RHnew);
        if (mres < 1e-14) break;
    }
    double h_res = 0.0, h_norm = 0.0;
    for (int i = 0; i < R; i++) {
        h_norm = max(h_norm, fabs(RH[i]));
        double rhs = 0.0;
        if (out_act[i] == 0) {
            for (int k = 0; k < 4; k++) rhs += 0.25 * ((out_sym[i][k] & 2) ? -1.0 : 1.0) * RH[out_nxt[i][k]];
        } else {
            rhs = (out_act[i] == 1) ? 1.0 : -1.0;
            for (int k = 0; k < 2; k++) rhs += 0.5 * ((out_sym[i][k] & 2) ? -1.0 : 1.0) * RH[out_nxt[i][k]];
        }
        h_res = max(h_res, fabs(rhs - RH[i]));
    }

    ofstream out(fn, ios::binary);
    out.write((char*)&R, sizeof(int32_t));
    for (int i = 0; i < R; i++) {
        out.write((char*)&out_pk[i], sizeof(uint64_t));
        out.write((char*)&out_act[i], sizeof(uint8_t));
        out.write((char*)&out_ss[i], sizeof(uint8_t));
        out.write((char*)out_nxt[i].data(), 4 * sizeof(int32_t));
        out.write((char*)out_sym[i].data(), 4 * sizeof(uint8_t));
        out.write((char*)out_cost[i].data(), 4 * sizeof(int8_t));
        out.write((char*)&RV[i], sizeof(double));
        out.write((char*)&RH[i], sizeof(double));
    }
    out.close();
    printf("  ==> SAVED %s: R=%d, dom_bad=%d, V=[%.10f, %.10f] (range [%.2f, %.2f]), H_norm=%.4f, H_res=%.3e\n",
           fn.c_str(), R, dom_bad, v_lo, v_hi, v_min, v_max, h_norm, h_res);
    fflush(stdout);
}

int main(int argc, char **argv) {
    int D = (argc >= 2) ? atoi(argv[1]) : 5;
    int max_sum = (argc >= 3) ? atoi(argv[2]) : 10;
    int max_gap = (argc >= 4) ? atoi(argv[3]) : 2;
    int nt = (argc >= 5) ? atoi(argv[4]) : 16;
    string out_prefix = (argc >= 6) ? argv[5] : "";

    unordered_map<uint64_t, int32_t> id_map;
    id_map.reserve(1 << 20);
    vector<AState> reps;
    vector<uint8_t> self_sym;

    auto get_id = [&](const AState &s) -> int32_t {
        AState rep{};
        auto [ck, sg, ss] = canon_full(s, &rep);
        auto it = id_map.find(ck);
        if (it != id_map.end()) return it->second;
        int32_t id = (int32_t)reps.size();
        id_map.emplace(ck, id);
        reps.push_back(rep);
        self_sym.push_back(ss ? 1 : 0);
        return id;
    };

    AState init{}; get_id(init);
    vector<Trans> tr;
    for (size_t idx = 0; idx < reps.size(); idx++) {
        AState s = reps[idx]; Trans t{};
        for (int bx = 0; bx < 2; bx++) for (int by = 0; by < 2; by++) {
            auto [ns, c] = step_both_raw(s, bx, by); prune_state(ns, D, max_sum, max_gap);
            t.b_nxt[bx * 2 + by] = get_id(ns); t.b_cost[bx * 2 + by] = (int8_t)c;
        }
        for (int b = 0; b < 2; b++) {
            auto [nsx, cx] = step_x_raw(s, b); prune_state(nsx, D, max_sum, max_gap);
            t.x_nxt[b] = get_id(nsx); t.x_cost[b] = (int8_t)cx;
            auto [nsy, cy] = step_y_raw(s, b); prune_state(nsy, D, max_sum, max_gap);
            t.y_nxt[b] = get_id(nsy); t.y_cost[b] = (int8_t)cy;
        }
        tr.push_back(t);
    }

    int N = (int)reps.size();
    vector<uint8_t> pol(N, 0);
    vector<double> V(N, 0.0);
    auto [glo, ghi] = solve_pi_parallel(tr, self_sym, pol, V, nt, 45);
    auto rq = get_reachable(tr, pol);
    printf("Teacher (D=%d, sum<=%d, gap<=%d): N=%d, pol_reach=%zu, bound=[%.8f, %.8f]\n",
           D, max_sum, max_gap, N, rq.size(), glo, ghi);
    fflush(stdout);

    // ITERATIVE MULTI-STAGE BOTTOM-UP LEAF PEELING!
    // At each stage, we work on the CURRENT closed state set (cur_reps, cur_tr, cur_ss, cur_pol, cur_V),
    // recompute exact stationary pi and best dominating parent INSIDE the current set,
    // peel 30% of states (downward-closed), re-solve PI, and save checkpoints!
    vector<AState> cur_reps = reps;
    vector<Trans> cur_tr = tr;
    vector<uint8_t> cur_ss = self_sym, cur_pol = pol;
    vector<double> cur_V = V;

    // Schedule of target kept sizes (aiming for clean final_reach around ~65k, ~49k, ~32k!)
    vector<int> stages = {350000, 220000, 140000, 95000, 72000, 56000, 40000, 28000};
    for (int stage_K : stages) {
        int M = (int)cur_reps.size();
        // Rebuild local hash map for current set
        unordered_map<uint64_t, int32_t> cmap;
        cmap.reserve(M * 2);
        for (int i = 0; i < M; i++) cmap[pack_astate(cur_reps[i])] = i;

        auto crq = get_reachable(cur_tr, cur_pol);
        if ((int)crq.size() <= stage_K) continue;

        auto cpi = compute_pi(cur_tr, cur_pol, crq);

        // Compute best dominating parent INSIDE cur_reps!
        vector<int32_t> parent(M, 0);
        vector<double> dv(M, 0.0);
        for (int u = 1; u < M; u++) {
            const AState &s = cur_reps[u];
            int32_t bp = 0; double bvp = cur_V[0];
            auto try_c = [&](AState c) {
                strip_plus1(c);
                auto [ck, sg, ss] = canon_full(c);
                auto it = cmap.find(ck);
                if (it != cmap.end() && it->second != u) {
                    if (cur_V[it->second] < bvp) { bvp = cur_V[it->second]; bp = it->second; }
                }
            };
            if (s.lx > 0) { AState c = s; c.lx--; try_c(c); }
            if (s.ly > 0) { AState c = s; c.ly--; try_c(c); }
            for (int r = 0; r < s.lx; r++) if (s.dx[r] < 1) { AState c = s; c.dx[r]++; try_c(c); }
            for (int r = 0; r < s.ly; r++) if (s.dy[r] < 1) { AState c = s; c.dy[r]++; try_c(c); }
            parent[u] = bp;
            dv[u] = max(0.0, bvp - cur_V[u]);
        }

        // Start from downward closure of crq
        vector<uint8_t> kept(M, 0);
        for (int u : crq) {
            int c = u;
            while (!kept[c]) { kept[c] = 1; if (c == 0) break; c = parent[c]; }
        }
        vector<int32_t> ch_cnt(M, 0);
        int cur_kept = 0;
        for (int u = 0; u < M; u++) if (kept[u]) { cur_kept++; if (u != 0) ch_cnt[parent[u]]++; }

        vector<double> mass = cpi;
        using P = pair<double, int32_t>;
        priority_queue<P, vector<P>, greater<P>> pq;
        for (int u = 1; u < M; u++) if (kept[u] && ch_cnt[u] == 0) pq.push({mass[u] * dv[u], u});

        while (cur_kept > stage_K && !pq.empty()) {
            auto [sc, u] = pq.top(); pq.pop();
            if (!kept[u] || ch_cnt[u] != 0) continue;
            double csc = mass[u] * dv[u];
            if (csc > sc * 1.0001 + 1e-18) { pq.push({csc, u}); continue; }
            kept[u] = 0; cur_kept--;
            int p = parent[u];
            mass[p] += mass[u];
            ch_cnt[p]--;
            if (p != 0 && ch_cnt[p] == 0) pq.push({mass[p] * dv[p], p});
        }

        // Redirect and compact
        vector<int32_t> redir(M, 0), nid(M, -1), klist;
        for (int u = 0; u < M; u++) { int c = u; while (!kept[c] && c != 0) c = parent[c]; redir[u] = c; }
        for (int u = 0; u < M; u++) if (kept[u]) { nid[u] = (int32_t)klist.size(); klist.push_back(u); }

        int NM = (int)klist.size();
        vector<AState> nreps(NM);
        vector<Trans> ntr(NM);
        vector<uint8_t> nss(NM), npol(NM);
        vector<double> nV(NM);
        for (int i = 0; i < NM; i++) {
            int u = klist[i];
            nreps[i] = cur_reps[u]; nss[i] = cur_ss[u]; npol[i] = cur_pol[u]; nV[i] = cur_V[u];
            const auto &t = cur_tr[u];
            for (int k=0;k<4;k++) { ntr[i].b_nxt[k] = nid[redir[t.b_nxt[k]]]; ntr[i].b_cost[k] = t.b_cost[k]; }
            for (int k=0;k<2;k++) { ntr[i].x_nxt[k] = nid[redir[t.x_nxt[k]]]; ntr[i].x_cost[k] = t.x_cost[k]; }
            for (int k=0;k<2;k++) { ntr[i].y_nxt[k] = nid[redir[t.y_nxt[k]]]; ntr[i].y_cost[k] = t.y_cost[k]; }
        }
        auto [plo, phi] = solve_pi_parallel(ntr, nss, npol, nV, nt, 40);
        auto nrq = get_reachable(ntr, npol);
        printf("  [Iter-Peel stage_K=%7d] kept=%7d, reach=%7zu, bound=[%.8f, %.8f]\n",
               stage_K, NM, nrq.size(), plo, phi);
        fflush(stdout);

        cur_reps.swap(nreps); cur_tr.swap(ntr); cur_ss.swap(nss); cur_pol.swap(npol); cur_V.swap(nV);

        if (!out_prefix.empty() && (nrq.size() <= 70000)) {
            string fn = out_prefix + "_R" + to_string(nrq.size()) + ".bin";
            dump_cert(fn, cur_reps, cur_tr, cur_ss, cur_pol, cur_V);
        }
    }
    return 0;
}
