// See attempts/four-eight.md for the quotient and lifting proof.
#include <algorithm>
#include <array>
#include <iostream>
#include <cstdlib>
#include <string>
using namespace std;
using Row=array<int,8>;
using Mat=array<Row,8>;
int cap(int u,int e){return min(4,u-17-2*e);}
Mat q{},bits{};
int deg[8], groupid[8][8];
long long counts[9],survive[9];
bool valid(int i){
    int d=0,s=0;
    for(int v:q[i]){d+=v; s+=v*(v-1);}
    if(d<10||d>13)return false;
    deg[i]=d;
    if(s>12-q[i][i]*max(0,23-2*d)-(3-q[i][i])*max(0,21-2*d))return false;
    for(int j=0;j<i;j++){
        int t=0;
        for(int k=0;k<8;k++)t+=q[i][k]*q[j][k];
        if(t>16-q[i][j]*max(0,23-d-deg[j])-(4-q[i][j])*max(0,21-d-deg[j]))return false;
    }
    return true;
}
void lift();
void rows(int i,int j,int sum){
    if(j==8) {
        if(!valid(i))return;
        counts[i+1]++;
        if(i==7){lift();return;}
        int s=0;
        for(int k=0;k<=i;k++){
            q[i+1][k]=q[k][i+1];
            s+=q[i+1][k];
        }
        int c=0;
        for(int k=i+2;k<8;k++){
            if(k>i+2 && (groupid[i][k]!=groupid[i][k-1] || q[i][k]!=q[i][k-1]))c++;
            groupid[i+1][k]=c;
        }
        rows(i+1,i+1,s);
        return;
    }
    int lo=(j>i+1 && groupid[i][j]==groupid[i][j-1])? q[i][j-1]:0;
    for(int x=lo;x<=min(j==i?3:4,13-sum);x++){
        q[i][j]=x;
        rows(i,j+1,sum+x);
    }
}
int rev[16], trans[16][4],w[16];
vector<int> choices[3][5];
bool elementary=false;
bool minimal(){
    Row p={0,1,2,3,4,5,6,7};
    do{
        for(int i=0;i<8;i++)for(int j=0;j<8;j++){
            int a=q[p[i]][p[j]], b=q[i][j];
            if(a<b)return false;
            if(a>b)goto pass;
        }
        pass:;
    }while(next_permutation(p.begin(),p.end()));
    return true;
}
// Given all blocks with smaller first index, assign the next block.
// Track cap residuals against earlier rows for each shift.
int sums[8][8][8][4];
void complete(int i,int j) {
    if(j==8) {
        survive[i]++;
        if(i==7) {
            cout<<"FOUND\n";
            for(auto row:bits){for(int x:row)cout<<x<<' ';cout<<endl;}
            exit(0);
        }
        for(int k=0;k<=i;k++)bits[i+1][k]=rev[bits[k][i+1]];
        return complete(i+1,0);
    }
    auto assign = [&](int x) {
        bits[i][j]=x;
        for(int k=0;k<=i;k++)for(int h=(k==i);h<4;h++){
            int v=(j?sums[i][j-1][k][h]:0)+w[x&trans[bits[k][j]][h]];
            int edge=k==i ? (i<=j?((bits[i][i]>>h)&1):0) : ((bits[i][k]>>h)&1);
            if(v>cap(deg[i]+deg[k],edge))return;
            sums[i][j][k][h]=v;
        }
        complete(i,j+1);
    };
    if(j<i)assign(bits[i][j]);
    else for(int x:choices[i==j?0:i==0?1:2][q[i][j]])assign(x);
}
int models=0;
void lift(){
    if(!minimal())return;
    ++models; complete(0,0);
}
int main(int argc,char**argv){
    if(argc!=2 || (string(argv[1])!="V4" && string(argv[1])!="C4"))return 1;
    elementary=string(argv[1])=="V4";
    for(int x=0;x<16;x++){
        bool least=true;
        w[x]=__builtin_popcount(x);
        for(int j=0;j<4;j++)if(x>>j&1)rev[x]|=1<<(elementary?j:(4-j)%4);
        for(int i=0;i<4;i++){
            for(int j=0;j<4;j++)if(x>>j&1)trans[x][i]|=1<<(elementary?(i^j):(i+j)%4);
            if(trans[x][i]<x)least=false;
        }
        if(!(x&1)&&x==rev[x])choices[0][w[x]].push_back(x);
        if(least)choices[1][w[x]].push_back(x);
        choices[2][w[x]].push_back(x);
    }
    rows(0,0,0);
    cout<<argv[1]<<" size prefixes";
    for(int i=1;i<=8;i++)cout<<' '<<counts[i];
    cout<<" models "<<models<<" full block rows";
    for(int i=0;i<8;i++)cout<<' '<<survive[i];
    cout<<endl;
}
