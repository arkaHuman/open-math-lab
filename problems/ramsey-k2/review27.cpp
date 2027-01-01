// A second test of R(K_{2,3},K_{2,15}) = 27. See review27.md.
// c++ -std=c++17 -O3 review27.cpp -o /tmp/review27
// No input. Any unexpected result or counterexample exits unsuccessfully.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = std::uint32_t;
using Word = std::uint64_t;
using Graph = std::array<Mask, 27>;
using Bits = std::vector<Word>;
constexpr Mask bit(int v) { return Mask(1) << v; }
int pop(Mask x) { return __builtin_popcount(x); }
void check(bool ok) {
    if (!ok) throw std::logic_error("verification failed");
}

// Colors are the complete rows, excluding the diagonal in both.
struct Row {
    int v;
    Mask red, blue;
    Row(int n, int i, Mask r): v(i), red(r), blue((bit(n)-1) ^ bit(i) ^ r) {}
};

bool compatible(Row x, Row y) {
    return !!(x.red & bit(y.v)) == !!(y.red & bit(x.v))
        && pop(x.red & y.red) <= 2 && pop(x.blue & y.blue) <= 14;
}

// Check a complete graph by counting each third vertex directly.
void verify(const Graph& g, int n, bool report) {
    int red[3]{}, blue[15]{};
    for (int u=0; u<n; ++u) {
        check(!(g[u] & bit(u)) && g[u] < bit(n));
        for (int v=0; v<u; ++v) {
            check(!!(g[u]&bit(v)) == !!(g[v]&bit(u)));
            int r=0, b=0;
            for (int w=0; w<n; ++w) if (w!=u && w!=v) {
                if (g[u]&g[v]&bit(w)) ++r;
                if (!((g[u]|g[v])&bit(w))) ++b;
            }
            check(r<=2 && b<=14);
            ++red[r]; ++blue[b];
        }
    }
    if (report) {
        std::cout << "26 red";
        for (int i=0; i<=2; ++i) if (red[i]) std::cout << ' ' << i << '=' << red[i];
        std::cout << "\n26 blue";
        for (int i=0; i<=14; ++i) if (blue[i]) std::cout << ' ' << i << '=' << blue[i];
        std::cout << '\n';
    }
}

// Build color 2 of the public ramsey-cells witness using cyclic differences.
// Source and the correspondence to order27.md are given in review27.md.
Graph lower() {
    Graph g{};
    for (int i=0; i<26; ++i) {
        int start = i<13 ? 0 : 13;
        int step = i<13 ? 2 : 6;
        g[i] |= bit(start+(i+step)%13) | bit(start+(i+13-step)%13);
    }
    for (int i=0; i<13; ++i) for (int d : {0,5,7,10,11}) {
        int j=13+(i+d)%13;
        g[i]|=bit(j);
        g[j]|=bit(i);
    }
    for (int i=0; i<26; ++i) {
        // Swapping orbits places this graph in the local mask convention.
        Mask seed = i<13 ? 16813217 : 2728128;
        for (int j=0; j<26; ++j) {
            int k=(j<13 ? 13 : 0)+(j-i+26)%13;
            check(!!(g[i]&bit(j)) == !!(seed&bit(k)));
        }
    }
    verify(g,26,true);
    return g;
}

// Vertices 0..6 are neighbors of the root 7. Their eight rows are
// fixed. Find a clique with one row from every remaining vertex.
// The order of the parts is fixed before recursion. Each support
// bitset encodes all compatible vertices of a later part.
struct Part {
    std::vector<Row> rows;
    std::vector<std::vector<Bits>> support;
};
using State = std::vector<Bits>;
struct Search {
    int n, count;
    std::array<std::vector<Mask>,9> subsets;
    std::vector<Part> parts;
    std::vector<State> levels;
    Graph result;
    Word nodes=0, options=0;

    explicit Search(int size): n(size), count(n-8) {
        for (Mask r=0; r<bit(count); ++r)
            if (pop(r)<=8) subsets[pop(r)].push_back(r<<8);
    }

    bool extend(int depth) {
        ++nodes;
        if (depth==count) return true;
        Part& part=parts[depth];
        auto& current=levels[depth];
        auto& next=levels[depth+1];
        for (size_t k=0; k<current[depth].size(); ++k) {
            for (Word w=current[depth][k]; w; w&=w-1) {
                int index=int(64*k)+__builtin_ctzll(w);
                Row r=part.rows[index];
                result[r.v]=r.red;
                auto& supports=part.support[index];
                if (supports.empty()) supports.resize(count);
                bool ok=true;
                for (int j=depth+1; j<count; ++j) {
                    Bits& allow=supports[j];
                    if (allow.empty()) {
                        const auto& other=parts[j].rows;
                        allow.resize(current[j].size());
                        for (size_t u=0; u<other.size(); ++u)
                            if (compatible(r,other[u])) allow[u/64] |= Word(1)<<(u%64);
                    }
                    Word any=0;
                    for (size_t l=0; l<allow.size(); ++l)
                        any |= (next[j][l]=current[j][l]&allow[l]);
                    if (!any) { ok=false; break; }
                }
                if (ok && extend(depth+1)) return true;
            }
        }
        return false;
    }

    bool solve(const Graph& fixed) {
        result=fixed;
        parts.clear();
        for (int i=8; i<n; ++i) {
            Mask prescribed=0;
            for (int j=0; j<8; ++j) if (fixed[j]&bit(i)) prescribed|=bit(j);
            parts.emplace_back();
            auto& p=parts.back();
            for (int d : {7,8}) for (Mask tail : subsets.at(d-pop(prescribed))) {
                if (tail&bit(i)) continue;
                Row r(n,i,prescribed|tail);
                bool allowed=true;
                for (int j=0; j<8; ++j)
                    if (!compatible(r,Row(n,j,fixed[j]))) { allowed=false; break; }
                if (allowed) p.rows.push_back(r);
            }
            if (p.rows.empty()) return false;
            options+=p.rows.size();
            p.support.resize(p.rows.size());
        }
        std::stable_sort(parts.begin(),parts.end(),[](const Part& a,const Part& b) {
            return a.rows.size()<b.rows.size();
        });
        levels.assign(count+1,State(count));
        for (int j=0; j<count; ++j) {
            size_t size=parts[j].rows.size();
            for (auto& state : levels) state[j].resize((size+63)/64);
            for (size_t k=0; k<size; ++k) levels[0][j][k/64]|=Word(1)<<(k%64);
        }
        return extend(0);
    }
};

void control(const Graph& witness) {
    // Expose just eight rows of the order-26 example. Look for a
    // completion, with no restriction to the prescribed automorphism.
    std::vector<int> names;
    for (int i=1; i<26; ++i) if (witness[0]&bit(i)) names.push_back(i);
    check(names.size()==7);
    names.push_back(0);
    for (int i=1; i<26; ++i) if (!(witness[0]&bit(i))) names.push_back(i);
    Graph fixed{};
    for (int i=0; i<8; ++i) for (int j=0; j<26; ++j)
        if (witness[names[i]]&bit(names[j])) fixed[i]|=bit(j);
    Search smaller(26);
    check(smaller.solve(fixed));
    verify(smaller.result,26,false);
    std::cout << "26 completion found and checked\n";
}

struct Generator {
    Search upper{27};
    std::array<Word,8> labeled{}, expanded{}, rows{}, calls{};
    int shapes=0, weight=0;

    void visit(const Graph& g) {
        int high=0;
        for (int i=0; i<7; ++i) {
            int d=pop(g[i]);
            if (d<7 || d>8) return;
            high+=d==8;
        }
        for (int i=0; i<8; ++i) for (int j=0; j<i; ++j)
            if (!compatible(Row(27,i,g[i]),Row(27,j,g[j]))) return;
        ++labeled[high];
        expanded[high]+=weight;
        Word v=upper.nodes, r=upper.options;
        if (upper.solve(g)) {
            verify(upper.result,27,false);
            for (auto x:upper.result) std::cerr << x << ' ';
            std::cerr << "\nAvoiding coloring found!\n";
            std::exit(2);
        }
        calls[high]+=upper.nodes-v;
        rows[high]+=upper.options-r;
    }
    // Place zero or more singleton columns in sorted order. Remaining
    // exterior vertices have no neighbors among the first seven.
    void singles(Graph& g, int next, int start) {
        visit(g);
        if (next==27) return;
        for (int i=start; i<7; ++i) {
            g[i]|=bit(next);
            singles(g,next+1,i);
            g[i]^=bit(next);
        }
    }
    void shape(const Graph& internal) {
        ++shapes;
        // Pick 16..19 of the 21 possible doubleton columns. Keep every
        // assignment to these labels, including isomorphic repeats.
        for (Mask pairs=0; pairs<bit(21); ++pairs) {
            if (pop(pairs)<16 || pop(pairs)>19) continue;
            Graph g=internal;
            int next=8, index=0;
            for (int i=0; i<7; ++i) for (int j=0; j<i; ++j)
                if (pairs&bit(index++)) {
                    g[i]|=bit(next); g[j]|=bit(next); ++next;
                }
            singles(g,next,0);
        }
    }
    // Components of maximum degree two are paths and cycles. Use type
    // 2*k for a path on k vertices, 2*k+1 for a cycle (k>=3).
    // run and autos are used only for reporting counts. Neither prunes
    // any branch. Equal components may be permuted among themselves.
    void components(Graph g, int used, int start, int run, int autos) {
        if (used==7) {
            check(5040%autos==0);
            weight=5040/autos;
            shape(g);
            return;
        }
        for (int type=start; type<=15; ++type) {
            int k=type/2;
            if (k>7-used || (type%2 && k<3)) continue;
            Graph next=g;
            auto edge=[&](int i,int j) { next[i]|=bit(j); next[j]|=bit(i); };
            for (int j=1; j<k; ++j) edge(used+j-1,used+j);
            if (type%2) edge(used,used+k-1);
            int copies=(type==start ? run+1 : 1);
            int internal=(type%2 ? 2*k : (k==1 ? 1 : 2));
            components(next,used+k,type,copies,autos*copies*internal);
        }
    }
    void run() {
        Graph base{};
        base[7]=bit(7)-1;
        for (int i=0; i<7; ++i) base[i]=bit(7);
        components(base,0,2,0,1);
        std::cout << "27 component multisets " << shapes << '\n';
        constexpr int choose7[]={1,7,21,35,35,21,7,1};
        for (int h=0; h<8; ++h) {
            check(expanded[h]%choose7[h]==0);
            std::cout << "high " << h << " valid " << labeled[h]
                      << " fixed-label " << expanded[h]/choose7[h]
                      << " rows " << rows[h]
                      << " calls " << calls[h] << '\n';
        }
        std::cout << "27 avoiding colorings: none\n";
    }
};
} // namespace

int main() {
    control(lower());
    Generator{}.run();
}
