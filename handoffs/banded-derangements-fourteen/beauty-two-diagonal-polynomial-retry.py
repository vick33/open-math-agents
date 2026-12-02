def two_diagonal_polynomial(w,a,b,prime):
    cs=[a*b%prime,-(a+b)%prime,1]
    for k in range(1,w):
        c=pow(a,w-k,prime)*pow(b,k,prime)%prime
        out=[0]*(len(cs)+w)
        for i in range(len(cs)):
            out[i]=(out[i]-c*cs[i])%prime
            out[i+w]=(out[i+w]+cs[i])%prime
        cs=out
    return cs
