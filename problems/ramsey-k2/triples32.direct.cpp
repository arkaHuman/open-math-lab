// Independent lift of triples32.cpp output, without modular equations.
// Read the surviving quotients for t=10 (normal or --loose).
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;

int M[10][10], S[10][10], P[10], d[10];
long long count_rows[11];

bool allowed(int i) {
    for (int j=0; j<i; ++j) for (int h=0; h<3; ++h) {
        int r=__builtin_popcount(P[i]&P[j]);
        for (int k=0; k<10; ++k) {
            int x=S[j][k];
            int shifted=((x<<h)|(x>>(3-h)))&7;
            r+=__builtin_popcount(S[i][k]&shifted);
        }
        int e=(S[i][j]>>h)&1;
        if (r>4 || 30-d[i]-d[j]+2*e+r>13) return false;
    }
    return true;
}

void extend(int i,int j) {
    if (i==10) return;
    if (j==10) {
        if (allowed(i)) {
            ++count_rows[i+1];
            extend(i+1,i+2);
        }
        return;
    }
    // If no earlier row restricted the origin of j, choose it here.
    bool fresh=true;
    for (int k=0;k<i;++k)
        if (M[k][j]==1 || M[k][j]==2) fresh=false;
    for (int mask=0;mask<8;++mask) {
        if (__builtin_popcount(mask)!=M[i][j]) continue;
        S[i][j]=mask;
        S[j][i]=(mask&1)|((mask&2)<<1)|((mask&4)>>1);
        extend(i,j+1);
        if (fresh) break;
    }
}

int main(int argc,char** argv) {
    bool loose=argc==2 && string(argv[1])=="--loose";
    if (argc!=1 && !loose) return 1;
    string word;
    while (cin>>word && word=="surviving") {
        int a,b;
        cin>>word>>a>>b;
        assert(word=="matrix" && a==0 && b==0);
        for (int i=0;i<10;++i) {
            cin>>P[i]>>word;
            assert(word.size()==10);
            d[i]=__builtin_popcount(P[i]);
            for (int j=0;j<10;++j) {
                M[i][j]=word[j]-'0';
                d[i]+=M[i][j];
            }
            S[i][i]=M[i][i]==0?0:6;
        }
        ++count_rows[0];
        extend(0,1);
    }
    for (auto v:count_rows) cout<<v<<" ";
    cout<<endl;
    assert(count_rows[0]==(loose?1080:10) && count_rows[10]==0);
}
