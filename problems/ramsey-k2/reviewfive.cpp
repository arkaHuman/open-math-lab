// Fixed-order 36, regular transitive construction search for R(K2,6,K2,15).
// Left translations preserve every edge. Enumerate inverse-closed
// subsets of nonidentity group elements of total size 13.
#include <array>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using mask_t = uint64_t;
constexpr int n=36;
using row_t = array<int,n>;
using table_t = array<row_t,n>;
table_t mul;
mask_t bit(int x){ return mask_t(1)<<x; }
int pop(mask_t x){return __builtin_popcountll(x);}
int inv[n];

int suffix[n+1];
vector<mask_t> parts;
string name;
uint64_t tested;
mask_t total;
void test_group();
uint64_t visits=0;
void search(int index,int left){
    if((++visits & 262143)==0 && double(clock())/CLOCKS_PER_SEC>108){
        cout<<"time limit in "<<name<<"\n"; exit(2);
    }
    if(!left){
        ++tested;
        for(int g=1;g<n;++g){
            mask_t translated=0;
            for(mask_t t=total;t;t&=t-1)
                translated|=bit(mul[g][__builtin_ctzll(t)]);
            if(pop(translated&total)>5-int(bool(total&bit(g))))return;
        }
        cout<<"FOUND "<<name<<" "<<total<<'\n';
        for(int x=0;x<n;x++){
            mask_t t=0;
            for(int i=1;i<n;i++)if(total&bit(i))t|=bit(mul[x][i]);
            cout<<t<<' ';
        }
        cout<<'\n'; exit(0);
    }
    if(left>suffix[index])return;
    search(index+1,left);
    mask_t p=parts[index];
    if(pop(p)>left)return;
    total|=p;
    search(index+1,left-pop(p));
    total^=p;
}
uint64_t choose(int a,int b){
    if(b<0 || a<b)return 0;
    uint64_t v=1;
    for(int i=1;i<=b;++i)v=v*(a-i+1)/i;
    return v;
}
void test_group(){
    parts.clear(); int invol=0;
    for(int i=0;i<n;i++){
        if(mul[i][0]!=i || mul[0][i]!=i)abort();
        inv[i]=-1;
        for(int j=0;j<n;j++){
            if(mul[i][j]==0)inv[i]=j;
            for(int k=0;k<n;k++)if(mul[mul[i][j]][k]!=mul[i][mul[j][k]])abort();
        }
        if(inv[i]<0 || mul[inv[i]][i]!=0)abort();
        if(i && inv[i]==i)invol++;
    }
    for(int i=1;i<n;i++)if(inv[i]>i)parts.push_back(bit(i)|bit(inv[i]));
    for(int i=1;i<n;i++)if(inv[i]==i)parts.push_back(bit(i));
    suffix[parts.size()]=0;
    for(int i=int(parts.size())-1;i>=0;i--)suffix[i]=suffix[i+1]+pop(parts[i]);
    tested=0; total=0;
    search(0,13);
    uint64_t expected=0;
    for(int j=0;j<=6;j++)expected+=choose(invol,13-2*j)*choose((35-invol)/2,j);
    if(tested!=expected)abort();
    cout<<name<<" involutions="<<invol<<" final candidates="<<tested<<endl;
}
int main(){
    // Normal subgroup N of order nine acted upon by H of order four.
    for(bool elementary:{false,true})for(bool klein:{false,true})
    for(int mode=0;mode<=(elementary?3:1);mode++){
        name=string(elementary?"C3^2":"C9")+" by "+(klein?"C2^2":"C4")+" mode "+to_string(mode);
        for(int x=0;x<n;x++)for(int y=0;y<n;y++){
            int a=x%9,b=y%9,h=x/9,k=y/9;
            int ab;
            if(!elementary) ab=(a+((mode&&(h%2))?9-b:b))%9;
            else{
                int i=b%3,j=b/3;
                if(mode==1&&(h%2))i=-i,j=-j;
                if(mode==2&&(h%2))i=-i;
                if(mode==3){
                    if(klein){if(h%2)i=-i;if(h/2)j=-j;}
                    else for(int t=0;t<h;t++){int s=-j;j=i;i=s;}
                }
                ab=(a%3+i+3)%3+3*((a/3+j+3)%3);
            }
            mul[x][y]=ab+9*(klein?(h^k):(h+k)%4);
        }
        test_group();
    }
    // Normal Klein four, acted upon by C9 or C3^2 through the 3-cycle.
    for(bool elementary:{false,true}){
        name=string("C2^2 by ")+(elementary?"C3^2":"C9");
        for(int x=0;x<n;x++)for(int y=0;y<n;y++){
            int a=x%4,b=y%4,h=x/4,k=y/4;
            if(b)b=(b-1+h)%3+1;
            int hk=elementary?((h%3+k%3)%3+3*((h/3+k/3)%3)):(h+k)%9;
            mul[x][y]=(a^b)+4*hk;
        }
        test_group();
    }
}
