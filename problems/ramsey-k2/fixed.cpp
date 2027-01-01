// Seeded heuristic: minimize codegree excess on representatives of cyclic orbits.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Word=uint64_t;
struct Edge {int u,v;};
int main(int argc, char** argv) {
    if(argc!=9) return 1;
    int n=atoi(argv[1]), a=atoi(argv[2]), b=atoi(argv[3]);
    int m=atoi(argv[4]),f=atoi(argv[5]),steps=atoi(argv[6]), reps=atoi(argv[7]);
    if(n<4||n>60||f<0||f>n||m<1||(n-f)%m||steps<1||reps<1||a<0||b<0) return 1;
    mt19937 gen(atoi(argv[8]));
    auto next=[&](int v) {return v>=n-f?v:(v/m)*m+(v+1)%m;};
    Word all=(Word(1)<<n)-1;
    vector<vector<int>> id(n,vector<int>(n,-1));
    vector<Edge> test;
    vector<vector<Word>> flip;
    for(int i=0;i<n;i++) for(int j=0;j<i;j++) if(id[i][j]<0){
        vector<Word> mask(n);
        for(int x=i,y=j;id[x][y]<0;x=next(x),y=next(y)){
            id[x][y]=id[y][x]=(int)test.size();
            mask[x]|=Word(1)<<y;
            mask[y]|=Word(1)<<x;
        }
        test.push_back({i,j});
        flip.push_back(mask);
    }
    int z=(int)test.size();
    vector<vector<int>> affected(z);
    for(int e=0;e<z;e++)for(int q=0;q<z;q++){
        auto [u,v]=test[q];
        if(flip[e][u]||flip[e][v]) affected[e].push_back(q);
    }
    vector<Word> adj(n);
    auto toggle=[&](int e){for(int i=0;i<n;i++)adj[i]^=flip[e][i];};
    auto common=[&](int q,bool red){
        auto [u,v]=test[q];
        return red?adj[u]&adj[v]:(all&~(adj[u]|adj[v]|(Word(1)<<u)|(Word(1)<<v)));
    };
    auto cost=[&](int q){
        int r=max(0,__builtin_popcountll(common(q,true))-a);
        int c=max(0,__builtin_popcountll(common(q,false))-b);
        return r*r+c*c;
    };
    int best=100000;
    vector<Word> top;
    vector<int> penalty(z);
    for(int restart=0;restart<reps && best;restart++){
        fill(adj.begin(),adj.end(),0);
        for(int e=0;e<z;e++)if(gen()%n < (n+a-b)/2)toggle(e);
        int score=0;
        for(int q=0;q<z;q++)score+=(penalty[q]=cost(q));
        for(int step=0;step<steps;step++){
            if(score<best) {best=score;top=adj;}
            if(!score)break;
            int e=gen()%z;
            if(gen()%4){
                int q=gen()%z;
                while(!penalty[q]) q=(q+1)%z;
                bool red=__builtin_popcountll(common(q,true))>a;
                Word w=common(q,red);
                int r=gen()%__builtin_popcountll(w);
                while(r--)w&=w-1;
                e=id[(gen()%2)?test[q].u:test[q].v][__builtin_ctzll(w)];
            }
            toggle(e);
            int delta=0;
            for(int q:affected[e])delta+=cost(q)-penalty[q];
            double t=0.12+1.3*pow(1.-double(step)/steps,2.);
            if(delta<=0 || double(gen())/4294967296.<exp(-delta/t)){
                score+=delta;
                for(int q:affected[e])penalty[q]=cost(q);
            }else toggle(e);
        }
        if(score<best) {best=score;top=adj;}
    }
    cout<<n<<" "<<a<<" "<<b<<" "<<m<<" "<<f<<" orbits "<<z<<" score "<<best<<endl;
    if(!best){for(auto x:top)cout<<x<<" "; cout<<endl;}
}
