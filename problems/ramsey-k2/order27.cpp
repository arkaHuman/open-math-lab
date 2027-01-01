// Complete neighborhood reconstruction for K_{2,3} versus K_{2,15}.
// C++17. The root is any vertex of degree seven. Its first g neighbors
// have degree eight, and the remaining 7-g have degree seven.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {
using namespace std;
using Mask = unsigned;
static_assert(sizeof(Mask) >= 4);
constexpr int M=7, N=19;
using Small=array<Mask,M>;
using Perm=array<int,M>;
using Big=array<Mask,N>;
int count(Mask a) { return __builtin_popcount(a); }
int first(Mask a) { return __builtin_ctz(a); }
constexpr Mask bit(int i) { return 1u<<i; }
constexpr Mask ALL=bit(N)-1;
int g;
bool audit=false;
Small A,C;
Big Y; // The neighbors of an exterior vertex in the seven-set
Small B; // The transpose relation
vector<Perm> perms,aut;
unsigned long long shapes,templates,feasible,options,maxOptions,nodes;

vector<pair<int,int>> edges;

// Compare the permuted adjacency array lexicographically to the original.
int compare(const Small &a, const Perm &p) {
    for(int i=0;i<M;++i) {
        Mask row=0;
        for(int j=0;j<M;++j)
            if(a[p[i]] & bit(p[j])) row |= bit(j);
        if(row != a[i]) return row < a[i] ? -1 : 1;
    }
    return 0;
}

struct Row {
    Mask z;
    int x;
};
using Choices = array<vector<Row>,N>;
array<Choices,N+1> pool;
Big Z;

// Propose all exterior neighbors z of vertex j for degree 7+x.
// common[i] counts the red common neighbors found so far with vertex i
// in the seven-set, including those inside the seven-set itself.
void buildRow(int j, int x, Mask z, int begin, int need, Small &common) {
    if(!need) {
        for(int i=0;i<M;++i){
            int cap = Y[j]&bit(i) ? 1+x+(i<g) : 2;
            if(common[i]>2 || int(common[i])>cap) return;
        }
        pool[0][j].push_back({z,x});
        return;
    }
    for(int k=begin;k<=N-need;++k) if(k!=j) {
        bool ok=true;
        for(Mask t=Y[k]; t; t&=t-1)
            if(++common[first(t)]>2) ok=false;
        if(ok) buildRow(j,x,z|bit(k),k+1,need-1,common);
        for(Mask t=Y[k]; t; t&=t-1) --common[first(t)];
    }
}

// pool[depth][j] contains the rows compatible with every assigned row.
// Choose a smallest list, try every row there, and filter all other lists.
void solve(Mask remaining, int depth) {
    ++nodes;
    if(!remaining) {
        cout<<"candidate "<<g<<'\n';
        for(auto a:A)cout<<a<<' ';
        cout<<'\n';
        for(auto y:Y)cout<<y<<' ';
        cout<<'\n';
        for(auto z:Z)cout<<z<<' ';
        cout<<endl;
        exit(2);
    }
    int j=first(remaining);
    auto &P=pool[depth];
    auto &D=pool[depth+1];
    for(Mask t=remaining;t;t&=t-1) {
        int k=first(t);
        if(P[k].size()<P[j].size()) j=k;
    }
    Mask rest = remaining ^ bit(j);
    for(auto r:P[j]) {
        bool ok=true;
        Z[j]=r.z;
        for(Mask t=rest; t; t&=t-1) {
            int k=first(t);
            D[k].clear();
            int cap=2-int(count(Y[j]&Y[k]));
            bool edge=r.z&bit(k);
            for(auto s:P[k]){
                if(bool(s.z&bit(j))!=edge) continue;
                int bound=cap-(!s.x&&!r.x&&edge);
                if(int(count(r.z&s.z))>bound)continue;
                D[k].push_back(s);
            }
            if(D[k].empty()){ok=false;break;}
        }
        if(ok) solve(rest,depth+1);
    }
}

// All the edges except those within the exterior set are now fixed.
void testY() {
    ++templates;
    if(audit) {
        cout << g;
        for(auto mask:A) cout << ' ' << mask;
        for(auto mask:C) cout << ' ' << mask;
        cout << endl;
        return;
    }
    for(int i=0;i<M;++i){
        B[i]=0;
        for(int j=0;j<N;++j) if(Y[j]&bit(i)) B[i]|=bit(j);
        for(int k=0;k<i;++k){
            int above=1+int(count(A[i]&A[k])+count(B[i]&B[k]));
            if(above>2 || (above>1 && i>=g && k>=g && (A[i]&bit(k))))return;
        }
    }
    for(int j=0;j<N;++j){
        pool[0][j].clear();
        Small common{};
        for(int i=0;i<M;++i) common[i]=count(A[i]&Y[j]);
        for(int x=0;x<=1;++x)
            buildRow(j,x,0,0,7+x-int(count(Y[j])),common);
        if(pool[0][j].empty())return;
        options+=pool[0][j].size();
        maxOptions=max(maxOptions,(unsigned long long)pool[0][j].size());
    }
    ++feasible;
    solve(ALL,0);
}

// C is the missing-edge graph in the seven-set. A pair not in C is used
// by one exterior vertex with two neighbors; other columns are singles or empty.
void chooseMissing(int begin,int need) {
    if(!need) {
        Small singles{};
        int total=0;
        for(int i=0;i<M;++i) {
            int n=(i<g)+int(count(C[i]))-int(count(A[i]));
            if(n<0)return;
            singles[i]=n;
            total+=n;
        }
        int doubles=0;
        for(int i=0;i<M;++i)doubles+=6-count(C[i]);
        if(doubles/2+total>N)return;
        for(const auto &p:aut)if(compare(C,p)<0)return;
        Y.fill(0);
        int j=0;
        for(int i=0;i<M;++i)for(int k=0;k<i;++k)
            if(!(C[i]&bit(k)))Y[j++]=bit(i)|bit(k);
        for(int i=0;i<M;++i)for(unsigned a=0;a<singles[i];++a)Y[j++]=bit(i);
        testY();
        return;
    }
    for(int k=begin;k<=int(edges.size())-need;++k){
        auto [i,j]=edges[k];
        C[i]|=bit(j);C[j]|=bit(i);
        chooseMissing(k+1,need-1);
        C[i]^=bit(j);C[j]^=bit(i);
    }
}

// A has been chosen. Pairs already sharing a second neighbor (or
// adjacent degree-seven pairs) must be missing from the two-element columns.
void shape() {
    int incidences=0;
    for(int i=0;i<M;++i) incidences+=6+(i<g)-int(count(A[i]));
    int missing=2*N-incidences;
    if(missing<0)return;
    C.fill(0);
    edges.clear();
    int fixed=0;
    for(int i=0;i<M;++i)for(int j=0;j<i;++j){
        if(count(A[i]&A[j])>1)return;
        bool ll=i>=g && j>=g && (A[i]&bit(j));
        if(ll && (A[i]&A[j]))return;
        if(ll || (A[i]&A[j])){
            C[i]|=bit(j);C[j]|=bit(i);
            ++fixed;
        } else edges.push_back({i,j});
    }
    if(fixed>2+missing)return;
    aut.clear();
    for(const auto &p:perms) {
        int c=compare(A,p);
        if(c<0)return;
        if(c==0)aut.push_back(p);
    }
    ++shapes;
    for(int empty=0;empty<=missing/2;++empty)
        if(2+missing-empty>=fixed) chooseMissing(0,2+missing-empty-fixed);
}

// Branch on each of the 21 unordered pairs in triangular index order.
void chooseA(int p) {
    if(p==21){shape();return;}
    int i=1;
    while(i*(i+1)/2<=p)++i;
    int j=p-i*(i-1)/2;
    chooseA(p+1);
    if(int(count(A[i]))<1+(i<g) && int(count(A[j]))<1+(j<g)){
        A[i]|=bit(j);A[j]|=bit(i);
        chooseA(p+1);
        A[i]^=bit(j);A[j]^=bit(i);
    }
}

void run() {
    for(g=0;g<=M;++g){
        Perm p;
        iota(p.begin(),p.end(),0);
        perms.clear();
        do {
            bool ok=true;
            for(int i=0;i<g;++i)if(p[i]>=g)ok=false;
            if(ok)perms.push_back(p);
        } while(next_permutation(p.begin(),p.end()));
        shapes=templates=feasible=options=maxOptions=nodes=0;
        chooseA(0);
        if(!audit) cout<<"g "<<g<<" shapes "<<shapes<<" templates "<<templates<<" feasible "<<feasible
            <<" choices "<<options<<" max "<<maxOptions<<" nodes "<<nodes<<endl;
    }
}
}

int main(int argc,char** argv) {
    audit=argc==2 && std::string(argv[1])=="--audit";
    if(argc!=1 && !audit) return 1;
    run();
}
