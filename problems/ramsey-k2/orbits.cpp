// Two regular orbits. Input from groups.py, one multiplication table per line.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask = uint32_t;
int m,a,b,G[18][18],inv[18];
Mask full;
inline int pc(Mask x){return __builtin_popcount(x);}
Mask translate(int i, Mask x, int j=0) {
    Mask y=0;
    while(x) {
        int k=__builtin_ctz(x);
        y|=1u<<G[G[i][k]][j];
        x&=x-1;
    }
    return y;
}
Mask inverse(Mask x) {
    Mask y=0;
    while(x) {
        y|=1u<<inv[__builtin_ctz(x)];
        x&=x-1;
    }
    return y;
}
struct Internal {
    Mask x;
    int red[18],blue[18];
};
vector<Internal> sets[19];
void prepare() {
    for(auto& v:sets)v.clear();
    for(Mask x=0;x<=full;x+=2) {
        if(inverse(x)!=x)continue;
        Internal s{};
        s.x=x;
        Mask y=full^x^1;
        bool ok=true;
        for(int i=1;i<m;i++) {
            s.red[i]=pc(x&translate(i,x));
            s.blue[i]=pc(y&translate(i,y));
            if(s.red[i]>a || s.blue[i]>b){ok=false; break;}
        }
        if(ok)sets[pc(x)].push_back(s);
    }
}
vector<Mask> allowed(Mask x) {
    int red[18],blue[18];
    for(int i=1;i<m;i++) {
        red[i]=a-pc(x&translate(i,x));
        blue[i]=b-pc((full^x)&translate(i,full^x));
        if(red[i]<0 || blue[i]<0)return {};
    }
    vector<Mask> options;
    for(int d=0;d<m;d++){
        int e=m-1-d,r=pc(x),s=m-r;
        if(d*(d-1)+r*(r-1)>(m-1)*a || e*(e-1)+s*(s-1)>(m-1)*b)continue;
        for(const auto& z:sets[d]){
            bool ok=true;
            for(int i=1;i<m;i++)
                if(z.red[i]>red[i] || z.blue[i]>blue[i]){ok=false; break;}
            if(ok)options.push_back(z.x);
        }
    }
    return options;
}
bool test(Mask x,Mask y,Mask l,Mask r) {
    int t=pc(x),d=pc(l)+pc(r);
    if(t*d>m*a || (m-t)*(2*m-2-d)>m*b)return false;
    for(int i=0;i<m;i++){
        int red=pc(l&translate(i,y))+pc(x&translate(i,r));
        int blue=2*m-2-(d+2*t)+2*((x>>i)&1)+red;
        if(red>a || blue>b)return false;
    }
    return true;
}
bool leader(Mask x) {
    for(int i=1;i<m;i++) if(translate(0,x,i)<x)return false;
    return true;
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    a=stoi(argv[1]); b=stoi(argv[2]);
    int serial=0;
    while(cin>>m){
        assert(1<=m && m<=18);
        for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            cin>>G[i][j];
            assert(cin && G[i][j]>=0 && G[i][j]<m);
        }
        for(int i=0;i<m;i++) {
            assert(G[i][0]==i && G[0][i]==i);
            inv[i]=-1;
            for(int j=0;j<m;j++){
                if(!G[i][j] && !G[j][i])inv[i]=j;
                for(int k=0;k<m;k++)
                    assert(G[G[i][j]][k]==G[i][G[j][k]]);
            }
            assert(inv[i]>=0);
        }
        full=(1u<<m)-1;
        prepare();
        long long reps=0,pairs=0;
        for(Mask x=0;x<=full;x++){
            if(!leader(x))continue;
            reps++;
            auto L=allowed(x);
            if(L.empty())continue;
            Mask y=inverse(x);
            auto R=allowed(y);
            for(auto l:L)for(auto r:R){
                pairs++;
                if(test(x,y,l,r)){
                    cout<<"witness "<<serial+1<<" "<<l<<" "<<x<<" "<<r<<endl;
                    for(int j=0;j<2;j++)for(int i=0;i<m;i++)
                        cout<<(translate(i,j?y:l) | (uint64_t(translate(i,j?r:x))<<m))<<" ";
                    cout<<endl;
                    return 0;
                }
            }
        }
        cout<<++serial<<" order "<<m<<" representatives "<<reps<<" candidate_pairs "<<pairs<<" none"<<endl;
    }
}
