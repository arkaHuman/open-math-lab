// Necessary conditions for order-three automorphisms, R(K2,5;K2,14).
#include <algorithm>
#include <string>
#include <cassert>
#include <cstdlib>
#include <ctime>
#include <iostream>
using namespace std;
int t, f;
bool loose;
// F = fixed graph masks, P = fixed neighbors of triples, col = transpose of P.
// A = degrees in F, k = number of incident triples, D = full fixed degrees.
// M = triple counts, d = full triple degrees. budget and room track slack.
int col[8];
int F[8], P[10], A[8], k[8], D[8], budget[8];
int M[10][10], d[10], room[10];
long long fixed_graphs, cols[9], mats[11], tick;
int pop(int x){return __builtin_popcount(x);}
int bit(int x, int i){return x>>i&1;}
int cap(int sum,int e){return min(4,sum-17-2*e);}
int slack(int sum,int e,int r){return (e?sum-19:4)-r;}
int total(int deg){return (deg-11)*(deg-11)+3;}
void limit(){
    if((++tick&1048575)==0 && double(clock())/CLOCKS_PER_SEC>110){
        cerr<<"TIMEOUT "<<fixed_graphs<<" "<<cols[f];
        for(int i=0;i<=t;i++)cerr<<" "<<mats[i];
        cerr<<endl;exit(2);
    }
}
void rows(int i);
// sum and cost are partial degree and within-triple red codegree.
void matrix_row(int i,int j,int sum,int cost,int prior){
    if(cost>4 || sum>13 || sum+(t-j)+(4-cost)<10)return;
    if(j<t){
        for(int x=(j==i?0:prior);x<=3;x+=(j==i?2:1)){
            M[i][j]=M[j][i]=x;
            int next=0;
            if(!loose && j>i && j+1<t && P[j]==P[j+1]){
                next=x;
                for(int a=0;a<i;a++)if(M[a][j]!=M[a][j+1])next=0;
            }
            matrix_row(i,j+1,sum+x,cost+x*(x-1)/2,next);
        }
        return;
    }
    // Two pairs within the triple, then one pair per fixed point.
    int e=M[i][i]/2;
    if(sum<10 || cost>cap(2*sum,e))return;
    d[i]=sum;
    int avail=total(sum)-2*slack(2*sum,e,cost);
    if(avail<0)return;
    int w[8], z[10];
    for(int u=0;u<f;u++){
        int r=pop(P[i]&F[u]);
        for(int a=0;a<t;a++)r+=M[i][a]*bit(P[a],u);
        e=bit(P[i],u);
        if(r>cap(sum+D[u],e))return;
        w[u]=slack(sum+D[u],e,r);
        avail-=w[u];
        if(avail<0 || budget[u]<3*w[u])return;
    }
    // Sum the bounds for three shifts against each completed row.
    for(int a=0;a<i;a++){
        int r=3*pop(P[i]&P[a]);
        for(int b=0;b<t;b++)r+=M[i][b]*M[a][b];
        int x=M[i][a], s=sum+d[a];
        if(r>x*cap(s,1)+(3-x)*cap(s,0))return;
        z[a]=x*(s-19)+(3-x)*4-r;
        avail-=z[a];
        if(avail<0 || room[a]<z[a])return;
    }
    for(int a=0;a<i;a++)room[a]-=z[a];
    room[i]=avail;
    for(int u=0;u<f;u++)budget[u]-=3*w[u];
    rows(i+1);
    for(int u=0;u<f;u++)budget[u]+=3*w[u];
    for(int a=0;a<i;a++)room[a]+=z[a];
}
void rows(int i){
    limit();
    mats[i]++;
    if(i==t){
        cout<<"surviving matrix"<<endl;
        for(int j=0;j<f;j++){
            assert(budget[j]==0);
            cout<<(j?" ":"")<<F[j];
        }
        cout<<endl;
        for(int a=0;a<t;a++){
            assert(room[a]==0);
            cout<<P[a]<<" ";
            for(int b=0;b<t;b++)cout<<M[a][b];
            cout<<endl;
        }
        return;
    }
    int sum=pop(P[i]),cost=sum;
    for(int j=0;j<i;j++){
        int x=M[i][j];
        sum+=x;cost+=x*(x-1)/2;
    }
    matrix_row(i,i,sum,cost,0);
}
// Build P one fixed vertex at a time, ordering interchangeable triples.
void columns(int u){
    limit();cols[u]++;
    if(u==f){
        rows(0);
        return;
    }
    for(int x=0;x<(1<<t);x++){
        if(pop(x)!=k[u])continue;
        bool ok=true;
        for(int a=1;a<t;a++)
            if(P[a]==P[a-1] && bit(x,a)>bit(x,a-1))ok=false;
        if(!ok)continue;
        int w[8],rem=total(D[u]);
        for(int v=0;v<u;v++){
            int r=3*pop(x&col[v])+pop(F[u]&F[v]),e=bit(F[u],v);
            if(r>cap(D[u]+D[v],e)){ok=false;break;}
            w[v]=slack(D[u]+D[v],e,r);
            rem-=w[v];
            if(w[v]>budget[v] || rem<0){ok=false;break;}
        }
        if(!ok)continue;
        col[u]=x;
        for(int a=0;a<t;a++)P[a]|=bit(x,a)<<u;
        budget[u]=rem;
        for(int v=0;v<u;v++)budget[v]-=w[v];
        columns(u+1);
        for(int v=0;v<u;v++)budget[v]+=w[v];
        for(int a=0;a<t;a++)P[a]&=~(1<<u);
    }
}
void degrees(int u){
    if(u==f){columns(0);return;}
    for(int q=0;q<=4;q++){
        int a=A[u]+3*q;
        if(a<10 || a>13)continue;
        k[u]=q;D[u]=a;
        degrees(u+1);
    }
}
// Ordered fixed prefixes. Among vertices with the same prefix choose
// one of maximum F-degree (omit this optional restriction in loose mode).
void graph(int i){
    if(i==f){
        fixed_graphs++;
        degrees(0);
        return;
    }
    for(int x=0;x<(1<<(f-i-1));x++){
        bool ok=true;
        for(int u=i+2;u<f;u++)
            if(F[u]==F[u-1] && bit(x,u-i-1)>bit(x,u-i-2))ok=false;
        if(!ok)continue;
        A[i]=pop(x)+pop(F[i]);
        for(int j=0;j<i;j++)
            if(!loose && ((F[i]^F[j])&((1<<j)-1))==0 && A[i]>A[j])ok=false;
        if(!ok)continue;
        int prev=F[i];
        F[i]|=x<<(i+1);
        for(int u=i+1;u<f;u++)F[u]|=bit(F[i],u)<<i;
        graph(i+1);
        for(int u=i+1;u<f;u++)F[u]&=~(1<<i);
        F[i]=prev;
    }
}
int main(int argc,char**argv){
    loose=argc==3 && string(argv[2])=="--loose";
    if(argc!=2 && !loose)return 1;
    t=atoi(argv[1]);
    if(t<8||t>10)return 1;
    f=32-3*t;
    graph(0);
    cout<<"triples "<<t<<", fixed "<<f<<", fixed graphs "<<fixed_graphs<<"\ncolumns";
    for(int i=0;i<=f;i++)cout<<" "<<cols[i];
    cout<<"\nmatrices";
    for(int i=0;i<=t;i++)cout<<" "<<mats[i];
    cout<<endl;
}
