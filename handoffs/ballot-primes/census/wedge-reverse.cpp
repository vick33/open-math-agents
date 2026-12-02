unsigned wedge_high(uint64_t n) {
    std::array<unsigned,16> digits{};
    static const std::array<int,10> horizontal={0,1,-1,0,0,0,0,0,0,0};
    static const std::array<int,10> vertical={0,0,0,1,-1,0,0,0,0,0};
    unsigned length=0, mask=15;
    int x=0,y=0;
    while(n){unsigned digit=n%10; n/=10; digits[length++]=digit; x+=horizontal[digit]; y+=vertical[digit];}
    while(length && mask){
        unsigned digit=digits[--length];
        if(x<0)return 0;
        int height=std::abs(y);
        unsigned allowed=(x>=2*height) | ((x>=height)<<1) | ((2*x>=height)<<2) | ((2*x*x>=y*y)<<3);
        mask &= allowed;
        x-=horizontal[digit]; y-=vertical[digit];
    }
    return mask;
}