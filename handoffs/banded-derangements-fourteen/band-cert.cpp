// Recover and certify the rational generating series over the prime field.
#include <NTL/lzz_pX.h>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace NTL;

int main(int argc, char **argv){
    if(argc!=4) return 2;
    const long p=65521, D=std::stol(argv[1]);
    zz_p::init(p);
    std::ifstream input(argv[2]);
    std::vector<long> data;
    for(long a;input>>a;){
        if(a<0||a>=p) throw std::runtime_error("invalid residue");
        data.push_back(a);
    }
    if(!input.eof() || (long)data.size()<2*D) throw std::runtime_error("incomplete coefficient list");
    vec_zz_p sample;
    sample.SetLength(2*D);
    zz_pX series;
    series.SetLength(data.size());
    for(long i=0;i<(long)data.size();i++){
        series[i]=to_zz_p(data[i]);
        if(i<2*D) sample[i]=series[i];
    }
    series.normalize();
    zz_pX h;
    MinPolySeq(h,sample,D);
    zz_pX Q=reverse(h,deg(h)),P;
    MulTrunc(P,series,Q,data.size());
    const zz_pX gcd=GCD(P,Q);
    std::cout<<"field "<<p<<" input_terms "<<data.size()<<" transfer_bound "<<D
             <<" degP "<<deg(P)<<" degQ "<<deg(Q)<<" Q0 "<<ConstTerm(Q)
             <<" Qtop "<<LeadCoeff(Q)<<" gcd "<<gcd<<std::endl;
    if(deg(P)>=D || deg(Q)!=D || !IsOne(ConstTerm(Q)) || !IsOne(gcd))
        throw std::runtime_error("full-degree certificate failed");
    std::ofstream out(argv[3]);
    for(long j=0;j<=deg(Q);j++) out<<rep(coeff(Q,j))<<'\n';
    return out.good()?0:3;
}
