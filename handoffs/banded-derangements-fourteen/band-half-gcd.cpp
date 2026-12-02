// Recover the diagonal Pade approximant to an exact transfer generating series.
#include <flint/nmod_poly.h>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
int main(int argc,char** argv){
    if(argc!=4)return 2;
    const unsigned long prime=65521;
    const long bound=std::stol(argv[1]);
    if(bound<=0 || bound>100000000)return 2;
    std::ifstream input(argv[2]);
    nmod_poly_t series,truncated,modulus,m11,m12,m21,m22,remainder1,remainder2,q,product,gcd;
    nmod_poly_struct* polys[]={series,truncated,modulus,m11,m12,m21,m22,remainder1,remainder2,q,product,gcd};
    for(auto ptr:polys)nmod_poly_init(ptr,prime);
    long terms=0;
    for(long c;input>>c;++terms){
        if(c<0 || c>=long(prime))throw std::runtime_error("out-of-field coefficient");
        nmod_poly_set_coeff_ui(series,terms,c);
    }
    if(!input.eof() || terms<2*bound)throw std::runtime_error("incomplete series");
    nmod_poly_set(truncated,series);
    nmod_poly_truncate(truncated,2*bound);
    nmod_poly_set_coeff_ui(modulus,2*bound,1);
    // M times (remainder1,remainder2) equals (x^(2D),truncated).
    // Therefore m11*truncated mod x^(2D) equals det(M)*remainder2.
    std::cerr<<"starting half-gcd, bound "<<bound<<std::endl;
    int sign=nmod_poly_hgcd(m11,m12,m21,m22,remainder1,remainder2,modulus,truncated);
    auto constant=nmod_poly_get_coeff_ui(m11,0);
    if(!constant || (sign!=1 && sign!=-1))throw std::runtime_error("invalid half-gcd");
    nmod_poly_scalar_mul_nmod(q,m11,n_invmod(constant,prime));
    nmod_poly_mullow(product,q,series,terms);
    std::cerr<<"denominator degree "<<nmod_poly_degree(q)<<" numerator degree "<<nmod_poly_degree(product)<<std::endl;
    nmod_poly_gcd(gcd,product,q);
    if(nmod_poly_degree(q)!=bound || nmod_poly_degree(product)>=bound || !nmod_poly_is_one(gcd))
        throw std::runtime_error("full-degree certificate failed");
    std::ofstream out(argv[3]);
    for(long i=0;i<=bound;++i)out<<nmod_poly_get_coeff_ui(q,i)<<'\n';
    out.close();
    if(!out)throw std::runtime_error("output write failed");
    std::cout<<"field "<<prime<<" input_terms "<<terms<<" transfer_bound "<<bound
             <<" degP "<<nmod_poly_degree(product)<<" degQ "<<nmod_poly_degree(q)<<" Q0 "
             <<nmod_poly_get_coeff_ui(q,0)<<" Qtop "<<nmod_poly_get_coeff_ui(q,bound)<<" gcd [1]"<<std::endl;
    for(auto ptr:polys)nmod_poly_clear(ptr);
}
