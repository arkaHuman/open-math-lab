// A finite gap for existential projection of NAND circuits.
//
// From the PvsNP project directory, using a C++20 compiler, run
//   mkdir -p .lake
//   c++ -std=c++20 -O3 -Wall -Wextra -pedantic experiments/nand_gap.cpp -o .lake/nand_gap
//   .lake/nand_gap
//
// Bit j of a truth table is the answer on the assignment whose input i
// is bit i of j. The four ordinary inputs occupy wires 0 through 3.
// In the projected circuit the witness occupies wire 4. Each gate adds
// the next wire and the final wire is the output.
//
// Exhaustion is computational evidence for this particular gate bound.
// It makes no asymptotic claim.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>

namespace {
using Mask = std::uint16_t;
constexpr Mask target = 0xdf19;
constexpr unsigned inputs = 4;
constexpr unsigned limit = 8;

struct Gate {
    unsigned a, b;
};

constexpr std::array<Gate, 8> with_witness{{
    {0, 4}, {1, 5}, {2, 6}, {1, 7}, {3, 7}, {0, 8}, {6, 10}, {9, 11}
}};
constexpr std::array<Gate, 9> deterministic{{
    {0, 0}, {1, 2}, {1, 4}, {1, 5}, {2, 5}, {0, 7}, {3, 8}, {6, 9}, {10, 11}
}};

// Check both upper bounds one assignment at a time, independently of
// the bit-parallel implementation used for the lower bound.
template<unsigned N, std::size_t S>
std::uint32_t truth_table(const std::array<Gate, S>& gates) {
    static_assert(N <= 5);
    std::uint32_t mask = 0;
    for (unsigned j = 0; j < (1u << N); ++j) {
        std::array<bool, N + S> wire{};
        for (unsigned i = 0; i < N; ++i)
            wire[i] = (j >> i) & 1u;
        unsigned next = N;
        for (auto [a, b] : gates) {
            if (a >= next || b >= next)
                throw std::logic_error("invalid wire in example");
            wire[next++] = !(wire[a] && wire[b]);
        }
        if (wire.back())
            mask |= std::uint32_t{1} << j;
    }
    return mask;
}

// Reduction to the cases enumerated below:
//
// * In Shannon.lean a read of an unwritten wire is always false. Replace
//   all such reads by constants. Fold constants in order using
//   NAND(0,x)=1 and NAND(1,x)=NAND(x,x). This never adds a gate.
// * Delete gates that cannot reach the output. For a nonconstant output
//   the result is either a bare input or a connected circuit using only
//   earlier wires. We include all four inputs and both constants for free.
// * Count all topologically numbered connected circuits at every smaller
//   size as well. Swapping NAND operands is immaterial, so each pair is
//   taken unordered, with repeated operands allowed.
struct Search {
    std::array<Mask, inputs + limit> wire{0xaaaa, 0xcccc, 0xf0f0, 0xff00};
    std::array<bool, 1u << 16> covered{};
    std::uint64_t leaves = 0;

    Search() {
        covered[0] = covered[0xffff] = true;
        for (unsigned i = 0; i < inputs; ++i)
            covered[wire[i]] = true;
    }

    Mask gate(unsigned a, unsigned b) const {
        return static_cast<Mask>(~(wire[a] & wire[b]));
    }

    void record(unsigned a, unsigned b) {
        covered[gate(a, b)] = true;
        ++leaves;
    }

    // 'pending' marks exactly the previous gates with no consumer yet.
    // In a connected circuit every such gate needs a consumer. Each
    // remaining gate except the last also needs one. Thus
    //   popcount(pending) + left - 1 <= 2 * left
    // is necessary, since there are only 2 * left operand slots.
    void visit(unsigned next, unsigned left, unsigned pending) {
        if (static_cast<unsigned>(std::popcount(pending)) > left + 1)
            return;

        if (left == 1) {
            // The last gate must read all remaining pending wires.
            if (pending == 0) {
                for (unsigned a = 0; a < next; ++a)
                    for (unsigned b = 0; b <= a; ++b)
                        record(a, b);
            } else {
                unsigned a = std::countr_zero(pending);
                unsigned rest = pending & (pending - 1);
                if (rest != 0)
                    record(a, std::countr_zero(rest));
                else
                    for (unsigned b = 0; b < next; ++b)
                        record(a, b);
            }
            return;
        }

        for (unsigned a = 0; a < next; ++a) {
            for (unsigned b = 0; b <= a; ++b) {
                wire[next] = gate(a, b);
                unsigned used = (1u << a) | (1u << b);
                visit(next + 1, left - 1, (pending & ~used) | (1u << next));
            }
        }
    }
};
} // namespace

int main() {
    const auto relation = truth_table<5>(with_witness);
    const auto projected = static_cast<Mask>(relation | (relation >> 16));
    const auto direct = truth_table<4>(deterministic);
    std::cout << std::hex
              << "8 gates with witness       0x" << relation << '\n'
              << "Existential projection     0x" << projected << '\n'
              << "9 gates without witness    0x" << direct << std::dec << '\n';
    if (relation != 0x5f19df11 || projected != target || direct != target) {
        std::cerr << "Upper-bound check failed.\n";
        return 1;
    }

    Search search;
    std::cout << "Gates   Connected circuits   Cumulative masks (inputs and constants free)\n";
    for (unsigned size = 0; size <= limit; ++size) {
        search.leaves = 0;
        if (size > 0)
            search.visit(inputs, size, 0);
        std::cout << std::setw(5) << size << std::setw(21) << search.leaves
                  << std::setw(19) << std::count(search.covered.begin(), search.covered.end(), true)
                  << std::endl;
        if (search.covered[target]) {
            std::cerr << "Lower-bound check failed. Target found at size " << size << ".\n";
            return 1;
        }
    }
    std::cout << "0xdf19 requires exactly 9 deterministic NAND gates.\n"
              << "One existential bit suffices with 8 NAND gates.\n";
}
