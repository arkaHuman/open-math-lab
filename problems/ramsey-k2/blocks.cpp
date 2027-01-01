// Look for simple graphs with a permutation on two or three equal orbits.
#include <cstdint>
#include <vector>
#include <iostream>
#include <cstdlib>
#include <algorithm>
using namespace std;
using W=uint64_t;
int m,q,a,b;
W mask,univ, row[3];
W rot(W x, int i){return ((x<<i)|(x>>(m-i)))&mask;}
int pop(W x){return __builtin_popcountll(x);}
bool check(int i, int j){
    W x=row[i],y=row[j],z=univ^x^(W(1)<<(m*i)),t=univ^y^(W(1)<<(m*j));
    for(int k=(i==j);k<m;++k){
        W yy=0,tt=0;
        for(int l=0;l<q;++l){
            yy|=rot((y>>(m*l))&mask,k)<<(m*l);
            tt|=rot((t>>(m*l))&mask,k)<<(m*l);
        }
        if(pop(x&yy)>a || pop(z&tt)>b)return false;
    }
    return true;
}
W neg(W x){
    W y=x&1;
    for(int i=1;i<m;++i)y|=((x>>i)&1)<<(m-i);
    return y;
}
void emit(){
    cout<<m<<" "<<q<<" "<<a<<" "<<b<<" ";
    for(int i=0;i<q;++i) cout<<row[i]<<" ";
    cout<<endl;
    exit(0);
}
int main(int argc,char**argv){
    if(argc!=5)return 1;
    m=atoi(argv[1]);q=atoi(argv[2]);a=atoi(argv[3]);b=atoi(argv[4]);
    if(!(m>=2 && m<=18 && (q==2||q==3)))return 1;
    mask=(1ull<<m)-1;univ=(1ull<<(q*m))-1;
    vector<W>S,M;
    for(W x=0;x<=mask;++x){
        if(!(x&1) && x==neg(x))S.push_back(x);
        bool leader=true;
        for(int i=1;i<m;++i)if(x>rot(x,i)){leader=false;break;}
        if(leader)M.push_back(x);
    }
    for(W x:S)for(W y:M)for(W z:(q==3?M:vector<W>{0})){
        if(q==3 && z<y)continue;
        row[0]=x|(y<<m)|(z<<(2*m));
        if(!check(0,0))continue;
        W g=neg(y),h=neg(z);
        for(W u:S)for(W v=0;v<=(q==3?mask:0);++v){
            row[1]=g|(u<<m)|(v<<(2*m));
            if(!check(1,1)||!check(0,1))continue;
            if(q==2)emit();
            W f=neg(v);
            for(W t:S){
                row[2]=h|(f<<m)|(t<<(2*m));
                if(check(2,2)&&check(0,2)&&check(1,2))emit();
            }
        }
    }
    cout<<"none "<<m<<" "<<q<<" "<<a<<" "<<b<<endl;
}
