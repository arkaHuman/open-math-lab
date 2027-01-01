// Lift quotient rows on the remaining orbit types for groups of order 9.
// kind 0 is cyclic. Kinds 1, 2, 3 use C3 x C3, with the second
// projection for triples numbered 4 and up in kinds 2 and 3.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using Bits=uint64_t;
int n[7], offset[7], kind, K[7][7], add[9][9], neg[9], big, total;
Bits adj[33], full=(Bits(1)<<33)-1;
vector<int> choices[7][7];
uint64_t visits[8];

int proj(int orbit,int x){
    return orbit<big ? x : (kind>=2 && orbit>=4 ? x/3 : x%3);
}
int sum_at(int t,int a,int b){
    return t<big ? add[a][b] : (a+b)%3;
}
void init_group(){
    for(int i=0;i<9;i++)for(int j=0;j<9;j++){
        int x=kind==0 ? (i+j)%9 : (i+j)%3+3*((i/3+j/3)%3);
        add[i][j]=x;
        if(!x)neg[i]=j;
    }
}
int translate(int j,int mask,int x){
    int answer=0;
    for(int a=0;a<n[j];a++)if(mask>>a&1)answer|=1<<sum_at(j,a,x);
    return answer;
}
// Normalize only blocks from orbit zero to the other orbits.
void init_choices(int i,int j){
    auto &v=choices[i][j];v.clear();
    for(int mask=0;mask<(1<<n[j]);mask++){
        if(__builtin_popcount(mask)!=K[i][j])continue;
        bool ok=true;
        if(i==j){
            if(mask&1)continue;
            for(int a=0;a<n[i];a++)
                if(((mask>>a)^(mask>>(i<big?neg[a]:(3-a)%3)))&1)ok=false;
        }
        if(i==0&&j!=0)
            for(int a=1;a<n[j];a++)if(translate(j,mask,a)<mask)ok=false;
        // For distinct triple kernels all nine cross edges agree.
        if(i>=big&&i<4&&j>=4&&kind>=2&&mask!=0&&mask!=7)ok=false;
        if(ok)v.push_back(mask);
    }
}
bool check(int a,int b){
    Bits u=adj[a],v=adj[b];
    if(__builtin_popcountll(u&v)>4)return false;
    return __builtin_popcountll(full&~(u|v|(Bits(1)<<a)|(Bits(1)<<b)))<=14;
}
void dfs(int i,int j){
    if(i==total){
        for(int a=0;a<33;a++){
            assert(!(adj[a]>>a&1));
            for(int b=0;b<a;b++)assert(((adj[a]>>b)&1)==((adj[b]>>a)&1)&&check(a,b));
        }
        cout<<"witness "<<kind<<endl;for(auto m:adj)cout<<m<<" ";cout<<endl;
        exit(0);
    }
    // Full rows 0 through i cannot change on further extension.
    if(j==total){
        for(int b=0;b<offset[i]+n[i];b++)if(b!=offset[i]&&!check(offset[i],b))return;
        ++visits[i+1];
        dfs(i+1,i+1);
        return;
    }
    for(int mask:choices[i][j]){
        for(int x=0;x<n[i];x++){
            int y=i<big?proj(j,x):x;
            int b=translate(j,mask,y);
            adj[offset[i]+x]&=~(((Bits(1)<<n[j])-1)<<offset[j]);
            adj[offset[i]+x]|=Bits(b)<<offset[j];
            if(i!=j)for(int a=0;a<n[j];a++){
                Bits &w=adj[offset[j]+a];
                w&=~(Bits(1)<<(offset[i]+x));
                w|=Bits(b>>a&1)<<(offset[i]+x);
            }
        }
        dfs(i,j+1);
    }
}
int main(){
    for(int batch=0;batch<2;batch++){
        total=batch?7:5;big=batch?2:3;
        for(int i=0;i<total;i++){
            n[i]=i<big?9:3;
            offset[i]=i?offset[i-1]+n[i-1]:0;
        }
        int r;if(!(cin>>r)||r!=(batch?55:47))return 1;
        vector<vector<int>> reps(r,vector<int>(total*total));
        for(auto &row:reps)for(auto &x:row)if(!(cin>>x))return 1;
        for(kind=batch?3:0;kind<(batch?4:3);kind++){
            init_group();
            fill(visits,visits+8,0);
            for(auto &raw:reps){
                fill(adj,adj+33,0);
                for(int i=0;i<total;i++)for(int j=0;j<total;j++){
                    K[i][j]=raw[total*i+j];
                    if(j>=i)init_choices(i,j);
                }
                visits[0]++;
                dfs(0,0);
            }
            cout<<kind;for(int i=0;i<=total;i++)cout<<" "<<visits[i];cout<<endl;
        }
    }
}
