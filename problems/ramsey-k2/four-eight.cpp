// Exhaust four semiregular orbits of size eight for R(K2,5;K2,14).
#include <algorithm>
#include <array>
#include <ctime>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Mat = array<array<int,4>,4>;
using Perm = array<int,4>;
int cap(int degreeSum,int edge){return min(4,degreeSum-17-2*edge);}
Mat quot{}, blocks{};
set<Mat> models;
int deg[4], labelled=0;
void quotients(int i){
    if(i==4){
        labelled++;
        Perm p{0,1,2,3};
        Mat least=quot;
        do{
            Mat cand;
            for(int j=0;j<4;j++)for(int k=0;k<4;k++)cand[j][k]=quot[p[j]][p[k]];
            least=min(least,cand);
        }while(next_permutation(p.begin(),p.end()));
        models.insert(least);
        return;
    }
    for(int r=0;r<=7;r++)for(int a=0;a<=8;a++)for(int b=0;b<=8;b++)for(int c=0;c<=8;c++){
        int d=r+a+b+c;
        if (d<10 || d>13)continue;
        if(r*(r-1)+a*(a-1)+b*(b-1)+c*(c-1)>(7-r)*cap(2*d,0)+r*cap(2*d,1))continue;
        array<int,4> t{a,b,c,r}; rotate(t.begin()+i,t.begin()+3,t.end());
        bool ok=true;
        for(int j=0;j<i;j++){
            if(t[j]!=quot[j][i]){ok=false;break;}
            int sum=0;
            for(int k=0;k<4;k++)sum+=quot[j][k]*t[k];
            if(sum>(8-t[j])*cap(d+deg[j],0)+t[j]*cap(d+deg[j],1)){ok=false;break;}
        }
        if(!ok)continue;
        quot[i]=t; deg[i]=d; quotients(i+1);
    }
}
int add8[8][8],rev[256],shifted[256][8],weights[256];
int inverse8[8];
vector<int> subsets[10],leaders[10],symmetric_sets[10];
void init(string name){
    for(int i=0;i<=8;i++){
        subsets[i].clear();leaders[i].clear();symmetric_sets[i].clear();
    }
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
        int r;
        if(name=="C8")r=(i+j)%8;
        else if(name=="E8")r=i^j;
        else {
            int a=i/4,b=j/4,x=i%4,y=j%4;
            r=4*(a^b)+(x+(a && name!="C4C2"?4-y:y)+(name=="Q8"?2*a*b:0))%4;
        }
        add8[i][j]=r;
        if(!r)inverse8[i]=j;
    }
    for(int s=0;s<256;s++){
        rev[s]=0;
        int w=weights[s]=__builtin_popcount(s);
        for(int j=0;j<8;j++)if(s>>j&1)rev[s]|=1<<inverse8[j];
        bool least=true;
        for(int t=0;t<8;t++){
            int x=0;
            for(int j=0;j<8;j++)if(s>>j&1)x|=1<<add8[t][j];
            shifted[s][t]=x;
            int y=0;
            for(int j=0;j<8;j++)if(s>>j&1)y|=1<<add8[j][t];
            if(y<s)least=false;
        }
        subsets[w].push_back(s);
        if(least)leaders[w].push_back(s);
        if(!(s&1)&&rev[s]==s)symmetric_sets[w].push_back(s);
    }
}
bool ok(int i,int j){
    for(int t=(i==j);t<8;t++){
        if(i==j&&t>inverse8[t])continue;
        int r=0;
        for(int k=0;k<4;k++)r+=weights[blocks[i][k]&shifted[blocks[j][k]][t]];
        if(r>cap(deg[i]+deg[j],blocks[i][j]>>t&1))return false;
    }
    return true;
}
long long tested[4];
void run(int i){
    const auto &p=quot[i];
    if(i==0){
        for(int a:symmetric_sets[p[0]])for(int b:leaders[p[1]])for(int c:leaders[p[2]])for(int d:leaders[p[3]]){
            blocks[0]={a,b,c,d};
            if(!ok(0,0))continue;
            blocks[1][0]=rev[b];blocks[2][0]=rev[c];blocks[3][0]=rev[d];
            tested[0]++;
            if((tested[0]&255)==0 && double(clock())/CLOCKS_PER_SEC>108){cout<<"TIMEOUT\n";exit(2);}
            run(1);
        }
    }else if(i==1){
        for(int a:symmetric_sets[p[1]])for(int b:subsets[p[2]])for(int c:subsets[p[3]]){
            blocks[1][1]=a;blocks[1][2]=b;blocks[1][3]=c;
            if(!ok(1,1)||!ok(0,1))continue;
            blocks[2][1]=rev[b];blocks[3][1]=rev[c];
            tested[1]++;run(2);
        }
    }else if(i==2){
        for(int a:symmetric_sets[p[2]])for(int b:subsets[p[3]]){
            blocks[2][2]=a;blocks[2][3]=b;
            if(!ok(2,2)||!ok(0,2)||!ok(1,2))continue;
            blocks[3][2]=rev[b];tested[2]++;run(3);
        }
    }else{
        for(int a:symmetric_sets[p[3]]){
            blocks[3][3]=a;
            if(!ok(3,3)||!ok(0,3)||!ok(1,3)||!ok(2,3))continue;
            tested[3]++;
            cout<<"FOUND\n";
            for(auto row:blocks){for(int v:row)cout<<v<<' ';cout<<'\n';}
            exit(0);
        }
    }
}
int main(int argc,char **argv){
    if(argc!=2 || !set<string>{"C8","C4C2","E8","D8","Q8"}.count(argv[1]))return 1;
    quotients(0); cout<<argv[1]<<" quotients "<<labelled<<" -> "<<models.size()<<endl;
    init(argv[1]);
    for(auto q:models){
        quot=q;
        fill(tested,tested+4,0);
        for(int i=0;i<4;i++){
            deg[i]=0;
            for(int v:quot[i]){cout<<v;deg[i]+=v;}
        }
        cout<<flush;
        run(0);
        for(auto x:tested)cout<<' '<<x;
        cout<<endl;
    }
}
