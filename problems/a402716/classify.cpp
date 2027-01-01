// Independent check for OEIS A402716 when n <= 11. C++17.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
namespace {
int n,k,a,goal;
int adj[11], alt[1<<11];
uint64_t tried, leaves, attaining, exceptions;
int bits(int x);
// Does the subgraph on vertices of degree at least 2 form a clique
// with balanced numbers of adjacent degree-one vertices?
bool balanced() {
    if (n<=2) return true;
    int core=0, lo=n, hi=0;
    for(int i=0;i<n;++i) if(bits(adj[i])>=2) core|=1<<i;
    for(int i=0;i<n;++i) if(core>>i&1) {
        if((adj[i]&core)!=(core^(1<<i))) return false;
        int d=bits(adj[i]&~core);
        lo=min(lo,d);hi=max(hi,d);
    }
    return hi-lo<=1;
}
int bits(int x){return __builtin_popcount(unsigned(x));}
bool connected() {
    int seen=1;
    while (true) {
        int old=seen;
        for(int i=0;i<n;++i) if(seen>>i&1) seen|=adj[i];
        if (old==seen) return bits(seen)==n;
    }
}
// A is an independent set [0,a). Next add b-th outside vertex.
// The alternating sum for every subset not meeting B is already set.
void search(int b,int used,int mindeg,int support) {
    if (b==k) {
        ++leaves;
        if (connected()) {
            if (support==goal) {
                ++attaining;
                if(!balanced()){
                    ++exceptions;
                    cout<<" other minimizer n="<<n<<" masks";
                    for(int t=0;t<n;t++) cout<<" "<<adj[t];
                    cout<<"\n";
                }
                return;
            }
            cerr<<"counterexample n="<<n<<" F="<<support<<" masks";
            for(int i=0;i<n;i++)cerr<<" "<<adj[i];
            cerr<<"\n"; exit(1);
        }
        return;
    }
    const int v=a+b, bit=1<<v;
    int limit=goal+1-(1<<k)+(1<<(b+1));  // Every future B-mask costs at least one.
    for(int d=mindeg;d<=a;++d) {
        // For T={v}, U ranges over all nonempty subsets of N_A(v).
        if (support+((1<<d)-1)+(1<<b)-1 >= limit) break;
        for(int seen=0;seen<(1<<used);++seen){
            int fresh=d-bits(seen);
            if(fresh<0 || used+fresh>a || (b==k-1 && used+fresh<a)) continue;
            int amask=seen+(((1<<fresh)-1)<<used);
            for(int bmask=0;bmask<(1<<b);++bmask) {
                ++tried;
                int mask=amask|(bmask<<a);
                int count=support;
                for(int s=0;s<bit && count<limit;++s) {
                    alt[s|bit]=alt[s]-alt[s&~mask];
                    count+=(alt[s|bit]!=0);
                }
                if(count>=limit) continue;
                adj[v]=mask;
                for(int i=0;i<v;++i) if(mask>>i&1) adj[i]|=bit;
                search(b+1,used+fresh,d,count);
                for(int i=0;i<v;++i) adj[i]&=~bit;
                adj[v]=0;
            }
        }
    }
}
}
int main(){
    // Includes the empty support, i.e. the all-zero input gives 1.
    const int target[]={0,1,2,4,6,10,14,22,30,41,57,73};
    for(n=2;n<=11;++n){
        goal=target[n];tried=leaves=attaining=exceptions=0;
        for(k=1;k<n && (1<<k)<=goal;++k) {
            a=n-k;
            fill(alt,alt+(1<<a),0);alt[0]=1;
            search(0,0,1,1);
        }
        if(!attaining || (n>=9 && exceptions)) return 2;
        cout<<"n="<<n<<" F>="<<goal<<" trials="<<tried<<" final candidates="<<leaves<<" attaining="<<attaining<<" exceptions="<<exceptions<<endl;
    }
}
