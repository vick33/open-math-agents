#include <cstdint>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <algorithm>
#include <string>

// Independent calculation with monic orthogonal polynomials, ascending coefficients.
template<uint32_t p> struct F {
    using U=uint32_t;
    static U mul(U a,U b){return uint64_t(a)*b%p;}
    static U sub(U a,U b){return a>=b?a-b:a+(p-b);}
    static U inv(U a){if(!a)throw std::runtime_error("division by zero");U e=p-2,b=a,r=1;while(e){if(e&1)r=mul(r,b);b=mul(b,b);e>>=1;}return r;}
    static std::vector<U> predictor(const std::vector<uint8_t>& s,U n,U& det){
        std::vector<std::vector<U>> A(n,std::vector<U>(n+1));
        for(U i=0;i<n;++i){for(U j=0;j<n;++j)A[i][j]=s[i+j];A[i][n]=sub(0,s[i+n]);}
        det=1;
        for(U j=0;j<n;++j){
            U i=j;while(i<n&&!A[i][j])++i;if(i==n)throw std::runtime_error("singular seed");
            if(i!=j){std::swap(A[i],A[j]);det=sub(0,det);}
            U d=A[j][j];det=mul(det,d);d=inv(d);
            for(U k=j;k<=n;++k)A[j][k]=mul(A[j][k],d);
            for(U h=0;h<n;++h)if(h!=j){U f=A[h][j];for(U k=j;k<=n;++k)A[h][k]=sub(A[h][k],mul(f,A[j][k]));}
        }
        std::vector<U> c(n+1);for(U j=0;j<n;++j)c[j]=A[j][n];c[n]=1;return c;
    }
    static U value(const std::vector<uint8_t>& s,const std::vector<U>& c,U r){
        uint64_t sum=0;for(U j=0;j<c.size();++j)sum+=uint64_t(c[j])*s[r+j];return sum%p;
    }
    static void run(U n){
        std::vector<uint8_t> sieve(4*n+3,1);sieve[0]=sieve[1]=0;
        for(U i=2;uint64_t(i)*i<sieve.size();++i)if(sieve[i])for(U j=i*i;j<sieve.size();j+=i)sieve[j]=0;
        std::vector<uint8_t> s(2*n);for(U i=0;i<s.size();++i)s[i]=sieve[2*i+3];
        U a,b;auto prev=predictor(s,8,a);auto c=predictor(s,9,b);
        U yp=value(s,prev,8),zp=value(s,prev,9);
        if(mul(a,yp)!=b)throw std::runtime_error("seed determinant check failed");
        U det=b;uint64_t digest=14695981039346656037ull;
        for(U r=9;r<n;++r){
            U y=value(s,c,r),z=value(s,c,r+1);
            if(!y){std::cout<<"zero order "<<r+1<<"\n";return;}
            U beta=mul(y,inv(yp));
            U alpha=sub(mul(z,inv(y)),mul(zp,inv(yp)));
            std::vector<U> next(r+2);
            for(U j=0;j<=r;++j){U t=j?c[j-1]:0;t=sub(t,mul(alpha,c[j]));if(j<r)t=sub(t,mul(beta,prev[j]));next[j]=t;}
            next[r+1]=1;prev.swap(c);c.swap(next);yp=y;zp=z;
            det=mul(det,y);digest=(digest^det)*1099511628211ull;
            if(r+1<=24||(r+1)%50000==0)std::cout<<r+1<<" "<<det<<"\n";
        }
        std::cout<<"field "<<p<<" range 8.."<<n<<" all nonzero; residue hash "<<digest<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;uint32_t n=std::stoul(argv[2]);if(n<10||n>1000000)return 2;
    if(std::string(argv[1])=="first")F<998244353>::run(n);
    else if(std::string(argv[1])=="second")F<1000000007>::run(n);else return 2;
}
