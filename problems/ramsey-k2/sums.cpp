#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
unsigned n,k,a;
int freq[64]; unsigned S[64];
bool search(unsigned c,unsigned start){
    if(c==k){
        for(unsigned i=0;i<c;++i)cout<<S[i]<<" ";
        cout<<endl; return true;
    }
    for(unsigned i=start;i<=n-(k-c);++i){
        bool ok=true;
        for(unsigned j=0;j<c;++j){
            unsigned d=i-S[j];
            ++freq[d]; ++freq[n-d];
            if(freq[d]>a || freq[n-d]>a)ok=false;
        }
        S[c]=i;
        if(ok&&search(c+1,i+1))return true;
        for(unsigned j=0;j<c;++j){
            unsigned d=i-S[j]; --freq[d]; --freq[n-d];
        }
    }
    return false;
}
int main(int argc,char **argv){
    if(argc!=4)return 1;
    n=atoi(argv[1]); k=atoi(argv[2]); a=atoi(argv[3]);
    if(n>63 || k>=n || k<2)return 1;
    cout<<"n="<<n<<" k="<<k<<" a="<<a<<" ";
    if(!search(1,1))cout<<"none"<<endl;
}
