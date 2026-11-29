// Verify the four-negative-mask case of the finite [13] AP-intersection problem.
// g++ -std=c++20 -O3 -march=native verify_four_negatives.cpp -o verify_four_negatives
// Run with no arguments for the domain of sets of size at least three. An
// optional argument sets the minimum member size, e.g. 1 for all nonempty sets.
// The executable requires no data files. No star, fractional-cover, or symmetry
// bound is used. A completed negative decision is based only on proper coloring.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
using Word = std::uint64_t;
constexpr int n = 13, universe_size = 1 << n, word_count = universe_size / 64;
constexpr int goal = 83;
std::array<bool, universe_size> is_ap{};

bool progression(Mask set) {
    if (!set) return false;
    int previous = std::countr_zero(set);
    set &= set - 1;
    if (!set) return true;
    int step = std::countr_zero(set) - previous;
    while (set) {
        int point = std::countr_zero(set);
        if (point - previous != step) return false;
        previous = point;
        set &= set - 1;
    }
    return true;
}

struct Bits {
    std::array<Word, word_count> words{};
    void add(int i) { words[i / 64] |= Word(1) << (i % 64); }
    void remove(int i) { words[i / 64] &= ~(Word(1) << (i % 64)); }
};

enum class Result { absent, found, unfinished };

struct CliqueSearch {
    std::vector<Mask> masks;
    std::vector<Bits> adjacent;
    int width;
    std::uint64_t nodes = 0, budget;

    CliqueSearch(std::vector<Mask> vertices, std::uint64_t node_budget)
        : masks(std::move(vertices)), width((masks.size() + 63) / 64), budget(node_budget) {
        std::array<int, universe_size> degree{};
        for (Mask a : masks)
            for (Mask b : masks) degree[a] += a != b && is_ap[a & b];
        std::sort(masks.begin(), masks.end(), [&](Mask a, Mask b) {
            return degree[a] != degree[b] ? degree[a] > degree[b] : a < b;
        });
        adjacent.resize(masks.size());
        for (int i = 0; i < int(masks.size()); ++i)
            for (int j = 0; j < int(masks.size()); ++j)
                if (i != j && is_ap[masks[i] & masks[j]]) adjacent[i].add(j);
    }

    Bits neighbors(const Bits& pool, int vertex) const {
        Bits child;
        for (int j = 0; j < width; ++j) child.words[j] = pool.words[j] & adjacent[vertex].words[j];
        return child;
    }

    // Emit independent classes consecutively. Every prefix ending in class k
    // therefore has clique number at most k.
    void color(Bits remaining, std::vector<int>& order, std::vector<int>& bound) const {
        for (int k = 1; ; ++k) {
            Bits available = remaining;
            bool nonempty = false;
            for (int w = 0; w < width; ++w) {
                while (available.words[w]) {
                    nonempty = true;
                    int v = 64 * w + std::countr_zero(available.words[w]);
                    remaining.remove(v);
                    available.remove(v);
                    order.push_back(v);
                    bound.push_back(k);
                    for (int j = w; j < width; ++j) available.words[j] &= ~adjacent[v].words[j];
                }
            }
            if (!nonempty) return;
        }
    }

    Result visit(Bits pool, int needed) {
        ++nodes;
        if (budget && nodes > budget) return Result::unfinished;
        if (needed == 0) return Result::found;
        std::vector<int> order, bound;
        color(pool, order, bound);
        for (int i = int(order.size())-1; i >= 0; --i) {
            if (bound[i] < needed) break;
            int v = order[i];
            pool.remove(v);
            auto result = visit(neighbors(pool, v), needed-1);
            if (result != Result::absent) return result;
        }
        return Result::absent;
    }

    Result decide(int needed) {
        Bits pool;
        for (int i = 0; i < int(masks.size()); ++i) pool.add(i);
        for (int i = int(masks.size())-1; i >= 0; --i) {
            pool.remove(i);
            auto result = visit(neighbors(pool, i), needed-1);
            if (result != Result::absent) return result;
        }
        return Result::absent;
    }
};

std::vector<Mask> common_neighbors(const std::vector<Mask>& domain, std::initializer_list<Mask> anchors) {
    std::vector<Mask> result;
    for (Mask s : domain) {
        bool valid = true;
        for (Mask a : anchors) if (s == a || !is_ap[s & a]) { valid = false; break; }
        if (valid) result.push_back(s);
    }
    return result;
}

int main(int argc, char** argv) {
    const int minimum = argc > 1 ? std::atoi(argv[1]) : 3;
    if (minimum < 1 || minimum > 3) return 2;
    std::vector<Mask> domain, features, negatives;
    for (Mask s = 1; s < universe_size; ++s) {
        is_ap[s] = progression(s);
        int k = std::popcount(s);
        if (k >= minimum) domain.push_back(s);
        if (is_ap[s] && (k == 3 || k == 4 || k == 6)) features.push_back(s);
    }
    for (Mask s : domain) {
        int k = std::popcount(s);
        int diag = (k-1)*(k-2)/2;
        for (Mask p : features) if ((s & p) == p) --diag;
        if (diag < 0) negatives.push_back(s);
    }
    if (negatives.size() != 31) throw std::runtime_error("unexpected negative mask count");
    std::printf("minimum=%d domain=%zu negatives=%zu\n", minimum, domain.size(), negatives.size());
    std::fflush(stdout);

    // A bounded preliminary search can eliminate every quartet containing a
    // particular pair. An inconclusive pair is never used for elimination.
    bool excluded[31][31]{};
    int pairs = 0, pair_exclusions = 0;
    std::uint64_t pair_nodes = 0, quartet_nodes = 0;
    for (int i = 0; i < 31; ++i) for (int j = i+1; j < 31; ++j) {
        Mask a = negatives[i], b = negatives[j];
        if (!is_ap[a & b]) continue;
        ++pairs;
        CliqueSearch search(common_neighbors(domain, {a,b}), 5000);
        auto result = search.decide(goal-2);
        pair_nodes += search.nodes;
        if (result == Result::found) { std::printf("FOUND pair %u %u\n", a,b); return 1; }
        if (result == Result::absent) { excluded[i][j] = true; ++pair_exclusions; }
    }
    std::printf("pairs=%d excluded=%d pair_nodes=%llu\n", pairs, pair_exclusions, (unsigned long long)pair_nodes);
    std::fflush(stdout);

    int quartets = 0, inherited = 0, solved = 0;
    for (int i = 0; i < 31; ++i) for (int j = i+1; j < 31; ++j)
    for (int k = j+1; k < 31; ++k) for (int l = k+1; l < 31; ++l) {
        Mask a = negatives[i], b = negatives[j], c = negatives[k], d = negatives[l];
        if (!is_ap[a&b] || !is_ap[a&c] || !is_ap[a&d] || !is_ap[b&c] || !is_ap[b&d] || !is_ap[c&d]) continue;
        ++quartets;
        if (excluded[i][j] || excluded[i][k] || excluded[i][l] || excluded[j][k] || excluded[j][l] || excluded[k][l]) {
            ++inherited;
            continue;
        }
        CliqueSearch search(common_neighbors(domain, {a,b,c,d}), 0);
        auto result = search.decide(goal-4);
        quartet_nodes += search.nodes;
        if (result != Result::absent) { std::printf("FOUND quartet %u %u %u %u\n",a,b,c,d); return 1; }
        ++solved;
        if (solved % 50 == 0) { std::printf("solved_directly=%d quartet_nodes=%llu\n",solved,(unsigned long long)quartet_nodes); std::fflush(stdout); }
    }
    std::printf("NO CLIQUE. quartets=%d inherited=%d solved_directly=%d quartet_nodes=%llu\n",
                quartets, inherited, solved, (unsigned long long)quartet_nodes);
    return 0;
}
