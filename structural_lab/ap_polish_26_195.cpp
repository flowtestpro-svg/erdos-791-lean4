// Structured Multi-AP Simulated Annealing + Exact Hole-Driven k-Swap Backtracking Polish for (l=26, m=195).

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <mutex>
#include <random>
#include <thread>
#include <vector>

struct Mask256 {
    uint64_t w[4]{0, 0, 0, 0};

    inline void clear() { w[0] = w[1] = w[2] = w[3] = 0; }
    inline void set_bit(int pos) { w[pos >> 6] |= (1ULL << (pos & 63)); }
    inline void clear_bit(int pos) { w[pos >> 6] &= ~(1ULL << (pos & 63)); }
    inline void xor_bit(int pos) { w[pos >> 6] ^= (1ULL << (pos & 63)); }
    inline bool get_bit(int pos) const { return (w[pos >> 6] >> (pos & 63)) & 1ULL; }

    inline void or_shifted(const Mask256& src, int s) {
        int ws = s >> 6;
        int bs = s & 63;
        if (bs == 0) {
            for (int i = ws; i < 4; ++i) w[i] |= src.w[i - ws];
        } else {
            int rs = 64 - bs;
            for (int i = ws; i < 4; ++i) {
                uint64_t val = src.w[i - ws] << bs;
                if (i > ws) val |= src.w[i - ws - 1] >> rs;
                w[i] |= val;
            }
        }
    }
};

inline Mask256 target_mask(int m) {
    Mask256 res;
    int fw = m >> 6;
    for (int i = 0; i < fw; ++i) res.w[i] = ~0ULL;
    int rem = m & 63;
    if (rem > 0 && fw < 4) res.w[fw] = (1ULL << rem) - 1ULL;
    return res;
}

inline int popcount256(const Mask256& m) {
    return __builtin_popcountll(m.w[0]) + __builtin_popcountll(m.w[1]) +
           __builtin_popcountll(m.w[2]) + __builtin_popcountll(m.w[3]);
}

inline int first_bit(const Mask256& m) {
    for (int i = 0; i < 4; ++i) {
        if (m.w[i]) return (i << 6) + __builtin_ctzll(m.w[i]);
    }
    return -1;
}

struct State {
    std::vector<int> s[4];
    Mask256 b[4];

    bool all_nonempty() const {
        return !s[0].empty() && !s[1].empty() && !s[2].empty() && !s[3].empty();
    }
};

inline Mask256 missing_bits(const State& st, const Mask256& tmask) {
    Mask256 direct, jk, jl, kl;
    for (int a : st.s[0]) {
        direct.or_shifted(st.b[1], a);
        direct.or_shifted(st.b[2], a);
        direct.or_shifted(st.b[3], a);
    }
    for (int a : st.s[1]) {
        jk.or_shifted(st.b[2], a);
        jl.or_shifted(st.b[3], a);
    }
    for (int a : st.s[2]) {
        kl.or_shifted(st.b[3], a);
    }

    auto adj_and = [](const Mask256& m) {
        Mask256 sh;
        sh.w[0] = m.w[0] << 1;
        sh.w[1] = (m.w[1] << 1) | (m.w[0] >> 63);
        sh.w[2] = (m.w[2] << 1) | (m.w[1] >> 63);
        sh.w[3] = (m.w[3] << 1) | (m.w[2] >> 63);
        Mask256 out;
        out.w[0] = (m.w[0] & sh.w[0]) & ~1ULL;
        out.w[1] = m.w[1] & sh.w[1];
        out.w[2] = m.w[2] & sh.w[2];
        out.w[3] = m.w[3] & sh.w[3];
        return out;
    };

    Mask256 c1 = adj_and(jk);
    Mask256 c2 = adj_and(jl);
    Mask256 c3 = adj_and(kl);

    Mask256 miss;
    for (int i = 0; i < 4; ++i) {
        uint64_t cov = direct.w[i] | c1.w[i] | c2.w[i] | c3.w[i];
        miss.w[i] = tmask.w[i] & ~cov;
    }
    return miss;
}

inline void candidates_for_hole(const State& st, int h, int m_lim, std::vector<std::pair<int, int>>& out) {
    out.clear();
    Mask256 seen[4];
    auto add_cand = [&](int g, int v) {
        if (v >= 0 && v < m_lim && !st.b[g].get_bit(v) && !seen[g].get_bit(v)) {
            seen[g].set_bit(v);
            out.emplace_back(g, v);
        }
    };
    for (int g = 1; g <= 3; ++g) {
        for (int b_val : st.s[g]) add_cand(0, h - b_val);
        for (int a_val : st.s[0]) add_cand(g, h - a_val);
    }
    if (h >= 1) {
        const int pairs[3][2] = {{1, 2}, {1, 3}, {2, 3}};
        for (auto& pr : pairs) {
            int g1 = pr[0], g2 = pr[1];
            bool has_hm1 = false, has_h = false;
            for (int x : st.s[g1]) {
                if (h - 1 - x >= 0 && st.b[g2].get_bit(h - 1 - x)) has_hm1 = true;
                if (h - x >= 0 && st.b[g2].get_bit(h - x)) has_h = true;
            }
            if (has_hm1 && !has_h) {
                for (int x : st.s[g2]) add_cand(g1, h - x);
                for (int x : st.s[g1]) add_cand(g2, h - x);
            } else if (!has_hm1 && has_h) {
                for (int x : st.s[g2]) add_cand(g1, h - 1 - x);
                for (int x : st.s[g1]) add_cand(g2, h - 1 - x);
            } else if (!has_hm1 && !has_h) {
                for (int x : st.s[g2]) {
                    if (st.b[g2].get_bit(x + 1)) add_cand(g1, h - 1 - x);
                }
                for (int x : st.s[g1]) {
                    if (st.b[g1].get_bit(x + 1)) add_cand(g2, h - 1 - x);
                }
            }
        }
    }
}

bool backtrack_add(State& st, int rem_adds, const Mask256& tmask, int m_lim, bool req_nonempty) {
    Mask256 miss = missing_bits(st, tmask);
    int n_miss = popcount256(miss);
    if (n_miss == 0) return (!req_nonempty || st.all_nonempty());
    if (rem_adds == 0) return false;
    if (n_miss > rem_adds * 22) return false;

    int h_lo = first_bit(miss);
    int h_hi = h_lo;
    for (int i = 3; i >= 0; --i) {
        if (miss.w[i]) {
            h_hi = (i << 6) + (63 - __builtin_clzll(miss.w[i]));
            break;
        }
    }
    std::vector<std::pair<int, int>> c_lo, c_hi;
    candidates_for_hole(st, h_lo, m_lim, c_lo);
    if (h_hi != h_lo) candidates_for_hole(st, h_hi, m_lim, c_hi);
    const auto& cands = (h_hi != h_lo && c_hi.size() < c_lo.size()) ? c_hi : c_lo;

    for (const auto& kv : cands) {
        int g = kv.first, v = kv.second;
        st.s[g].push_back(v);
        st.b[g].set_bit(v);
        if (backtrack_add(st, rem_adds - 1, tmask, m_lim, req_nonempty)) return true;
        st.b[g].clear_bit(v);
        st.s[g].pop_back();
    }
    return false;
}

bool exact_swap_polish(State& st, const Mask256& tmask, int m_lim, std::mt19937_64& rng,
                       std::atomic<bool>& found, bool req_nonempty) {
    std::vector<std::pair<int, int>> elems;
    for (int g = 0; g < 4; ++g) {
        for (int x : st.s[g]) elems.emplace_back(g, x);
    }
    if (elems.size() != 26) return false;

    auto remove_elem = [&](int g, int v) {
        st.b[g].clear_bit(v);
        auto it = std::find(st.s[g].begin(), st.s[g].end(), v);
        st.s[g].erase(it);
    };
    auto restore_elem = [&](int g, int v) {
        st.b[g].set_bit(v);
        st.s[g].push_back(v);
    };

    for (size_t i = 0; i < 26 && !found.load(std::memory_order_relaxed); ++i) {
        remove_elem(elems[i].first, elems[i].second);
        if (backtrack_add(st, 1, tmask, m_lim, req_nonempty)) return true;
        for (size_t j = i + 1; j < 26; ++j) {
            remove_elem(elems[j].first, elems[j].second);
            if (backtrack_add(st, 2, tmask, m_lim, req_nonempty)) return true;
            restore_elem(elems[j].first, elems[j].second);
        }
        restore_elem(elems[i].first, elems[i].second);
    }

    for (int t = 0; t < 400 && !found.load(std::memory_order_relaxed); ++t) {
        int i = (int)(rng() % 26);
        int j = (int)(rng() % 26);
        int k = (int)(rng() % 26);
        if (i == j || i == k || j == k) continue;
        remove_elem(elems[i].first, elems[i].second);
        remove_elem(elems[j].first, elems[j].second);
        remove_elem(elems[k].first, elems[k].second);
        if (backtrack_add(st, 3, tmask, m_lim, req_nonempty)) return true;
        restore_elem(elems[k].first, elems[k].second);
        restore_elem(elems[j].first, elems[j].second);
        restore_elem(elems[i].first, elems[i].second);
    }
    return false;
}

struct APBlock {
    int g;
    int start;
    int step;
    int len;
};

inline bool materialize_aps(const std::vector<APBlock>& blks, int m_lim, State& st, bool req_nonempty) {
    for (int g = 0; g < 4; ++g) {
        st.s[g].clear();
        st.b[g].clear();
    }
    int tot = 0;
    for (const auto& blk : blks) {
        for (int i = 0; i < blk.len; ++i) {
            int v = blk.start + i * blk.step;
            if (v < 0 || v >= m_lim) return false;
            if (!st.b[blk.g].get_bit(v)) {
                st.b[blk.g].set_bit(v);
                st.s[blk.g].push_back(v);
                tot++;
            }
        }
    }
    return tot == 26 && (!req_nonempty || st.all_nonempty());
}

int main() {
    constexpr int TARGET_M = 195;
    constexpr double MAX_SECONDS = 20.0;
    constexpr bool REQ_ALL_NONEMPTY = true;
    Mask256 tmask = target_mask(TARGET_M);

    auto t_start = std::chrono::steady_clock::now();
    std::atomic<bool> found{false};
    std::atomic<int> min_ap_cost{999};
    std::mutex out_mtx;
    State winning_state;

    unsigned n_threads = std::max(4u, std::min(8u, std::thread::hardware_concurrency()));
    std::vector<std::thread> workers;

    for (unsigned tid = 0; tid < n_threads; ++tid) {
        workers.emplace_back([&, tid]() {
            std::mt19937_64 rng(2026791ULL + tid * 7919ULL);
            std::uniform_real_distribution<double> u01(0.0, 1.0);

            while (!found.load(std::memory_order_relaxed)) {
                double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                if (elapsed >= MAX_SECONDS) break;

                std::vector<APBlock> blks(8);
                if (rng() % 3 == 0) {
                    int s = 2 + (int)(rng() % 3);
                    int v = std::max(3, 21 - 4 * s);
                    int b = 2 * s + v * (s + 1);
                    blks[0] = {0, 0, s, 2};
                    blks[1] = {0, std::min(150, b), s, s + 1};
                    blks[2] = {1, 0, 1, s};
                    blks[3] = {1, std::min(160, 130 + (int)(rng() % 20)), 1, s + 1};
                    blks[4] = {2, 2 * s, s + 1, v};
                    blks[5] = {2, 0, 1, 0};
                    blks[6] = {3, std::min(150, 2 * b), 1, s + 1};
                    blks[7] = {3, 0, 1, 0};
                } else {
                    for (int k = 0; k < 8; ++k) {
                        blks[k].g = k >> 1;
                        blks[k].start = (k % 2 == 0 && blks[k].g < 2) ? 0 : (int)(rng() % 150);
                        blks[k].step = 1 + (int)(rng() % 6);
                        blks[k].len = (k % 2 == 0) ? 4 : 2;
                    }
                }
                int cur_sum = 0;
                for (auto& x : blks) cur_sum += x.len;
                while (cur_sum < 26) { blks[rng() % 8].len++; cur_sum++; }
                while (cur_sum > 26) {
                    int k = rng() % 8;
                    int g = blks[k].g;
                    int g_tot = blks[2 * g].len + blks[2 * g + 1].len;
                    if (blks[k].len > 0 && (!REQ_ALL_NONEMPTY || g_tot > 1)) {
                        blks[k].len--;
                        cur_sum--;
                    }
                }

                State st;
                for (int fix = 0; fix < 200 && !materialize_aps(blks, TARGET_M, st, REQ_ALL_NONEMPTY); ++fix) {
                    int k = rng() % 8;
                    if (blks[k].len > 0) {
                        int max_s = std::max(1, TARGET_M - (blks[k].len - 1) * blks[k].step);
                        blks[k].start = (int)(rng() % max_s);
                        if (fix > 100 && blks[k].step > 1) blks[k].step--;
                    }
                }
                if (!materialize_aps(blks, TARGET_M, st, REQ_ALL_NONEMPTY)) continue;

                int cost = popcount256(missing_bits(st, tmask));
                if (cost == 0) {
                    std::lock_guard<std::mutex> lk(out_mtx);
                    if (!found.exchange(true)) winning_state = st;
                    return;
                }

                constexpr int AP_STEPS = 80000;
                State best_local = st;
                int best_local_cost = cost;

                for (int step = 0; step < AP_STEPS && !found.load(std::memory_order_relaxed); ++step) {
                    double temp = 4.5 * std::pow(0.15 / 4.5, (double)step / AP_STEPS);
                    auto cand_blks = blks;
                    int mv = (int)(rng() % 4);
                    int k = (int)(rng() % 8);
                    if (mv == 0) {
                        static const int ds[10] = {-13, -5, -3, -2, -1, 1, 2, 3, 5, 13};
                        cand_blks[k].start = (u01(rng) < 0.75) ? (cand_blks[k].start + ds[rng() % 10]) : (int)(rng() % 175);
                    } else if (mv == 1) {
                        cand_blks[k].step = (u01(rng) < 0.7)
                            ? std::max(1, cand_blks[k].step + ((rng() & 1) ? 1 : -1))
                            : (1 + (int)(rng() % 10));
                    } else if (mv == 2) {
                        int k2 = (int)(rng() % 8);
                        int g = cand_blks[k].g;
                        int g_tot = cand_blks[2 * g].len + cand_blks[2 * g + 1].len;
                        if (k != k2 && cand_blks[k].len > 0 && (!REQ_ALL_NONEMPTY || g == cand_blks[k2].g || g_tot > 1)) {
                            cand_blks[k].len--;
                            cand_blks[k2].len++;
                            if (cand_blks[k2].len == 1) {
                                cand_blks[k2].start = (int)(rng() % 175);
                                cand_blks[k2].step = 1 + (int)(rng() % 6);
                            }
                        } else continue;
                    } else {
                        int cut = 30 + (int)(rng() % 120);
                        int delta = (rng() & 1) ? 1 : -1;
                        for (auto& b : cand_blks) if (b.start >= cut) b.start += delta;
                    }

                    State cand_st;
                    if (!materialize_aps(cand_blks, TARGET_M, cand_st, REQ_ALL_NONEMPTY)) continue;
                    int nc = popcount256(missing_bits(cand_st, tmask));
                    if (nc == 0) {
                        std::lock_guard<std::mutex> lk(out_mtx);
                        if (!found.exchange(true)) winning_state = cand_st;
                        return;
                    }
                    if (nc <= cost || u01(rng) < std::exp((cost - nc) / temp)) {
                        blks = cand_blks;
                        st = cand_st;
                        cost = nc;
                        if (cost < best_local_cost) {
                            best_local_cost = cost;
                            best_local = st;
                            int prev = min_ap_cost.load();
                            while (cost < prev && !min_ap_cost.compare_exchange_weak(prev, cost)) {}
                        }
                    }
                }

                if (best_local_cost <= 5 && !found.load(std::memory_order_relaxed)) {
                    State pol = best_local;
                    if (exact_swap_polish(pol, tmask, TARGET_M, rng, found, REQ_ALL_NONEMPTY)) {
                        std::lock_guard<std::mutex> lk(out_mtx);
                        if (!found.exchange(true)) winning_state = pol;
                        return;
                    }
                }
            }
        });
    }

    for (auto& th : workers) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    if (!found.load()) {
        std::cerr << "Nonempty-4-set AP-polish ended after " << elapsed << "s (min_ap_cost=" << min_ap_cost.load() << ")\n";
        return 1;
    }

    for (int g = 0; g < 4; ++g) std::sort(winning_state.s[g].begin(), winning_state.s[g].end());
    std::filesystem::path out_path = std::filesystem::path(__FILE__).parent_path() / "witness_26_195_4nonempty.json";
    std::ofstream out(out_path);
    out << "{\n  \"l\": 26,\n  \"m\": 195,\n  \"sets\": [\n";
    for (int g = 0; g < 4; ++g) {
        out << "    [";
        for (size_t i = 0; i < winning_state.s[g].size(); ++i) {
            if (i) out << ", ";
            out << winning_state.s[g][i];
        }
        out << "]" << (g < 3 ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
    out.close();

    std::cout << "Verified 4-nonempty-set l=26, m=195 witness in " << elapsed << "s.\n";
    for (int g = 0; g < 4; ++g) {
        std::cout << "Set " << g << " (" << winning_state.s[g].size() << "):";
        for (int x : winning_state.s[g]) std::cout << " " << x;
        std::cout << "\n";
    }
    return 0;
}
