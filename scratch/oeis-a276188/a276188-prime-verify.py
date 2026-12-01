"""Verify every prime-index exclusion independently. Use -O neither here nor in the census verifier."""
from math import gcd,isqrt
from pathlib import Path
import ctypes,ctypes.util,json,sys
def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def make_powmod():
    # The optional GMP backend only accelerates one modular exponentiation.
    # Python's built-in pow reproduces the identical test when --pure is given.
    if '--pure' in sys.argv:return lambda a,v:pow(a,v-1,v)==1
    soname=ctypes.util.find_library('gmp')
    if not soname:return lambda a,v:pow(a,v-1,v)==1
    lib=ctypes.CDLL(soname)
    class Z(ctypes.Structure):
        _fields_=[('alloc',ctypes.c_int),('size',ctypes.c_int),('limbs',ctypes.c_void_p)]
    ptr=ctypes.POINTER(Z)
    def fn(name,types,ret=None):
        f=getattr(lib,'__gmpz_'+name);f.argtypes=types;f.restype=ret;return f
    init=fn('init',[ptr]);fset=fn('set_str',[ptr,ctypes.c_char_p,ctypes.c_int],ctypes.c_int)
    ui=ctypes.c_ulong;setui=fn('set_ui',[ptr,ui]);sub=fn('sub_ui',[ptr,ptr,ui])
    powm=fn('powm',[ptr,ptr,ptr,ptr]);cmpui=fn('cmp_ui',[ptr,ui],ctypes.c_int)
    v,e,a,o=map(ctypes.pointer,[Z(),Z(),Z(),Z()])
    for k in (v,e,a,o):init(k)
    def test(base,num):
        assert fset(v,format(num,'x').encode(),16)==0
        setui(a,base);sub(e,v,1);powm(o,a,e,v);return cmpui(o,1)==0
    return test

if __name__=='__main__':
    here=Path(__file__).parent
    records=[l.split() for l in (here/'prime-branch.txt').read_text().splitlines()]
    assert [int(r[0]) for r in records]==[n for n in range(3,10_001,2) if isprime(n)]
    by={int(n):(c,t,int(d)) for n,c,t,d in records}
    census=json.loads((here/'a276188-census-data.json').read_text())
    certificates=json.loads((here/'a276188-prime-certs.json').read_text())
    from runpy import run_path
    proven=run_path(str(here/'a276188-verify.py'))['verify'](census,certificates)
    assert proven['unresolved']==[]
    data={r['n']:r for r in census['rows']}
    passes=make_powmod();lH,H,lP,P=1,1,0,1;hits=[];ds=ws=0
    for n in range(1,10_001):
        if n in by:
            c,t,d=by[n]
            if t=='both':
                assert c=='-' and d==0 and data[n]['factors']==[[[H,1]],[[P,1]]]
                hits.append(n)
            else:
                assert c in ('0','1')
                v=(H,P)[int(c)]
                assert 1<d<v
                if t=='d':assert v%d==0;ds+=1
                else:
                    assert t=='w' and gcd(d,v)==1 and not passes(d,v)
                    if n<=400:assert pow(d,v-1,v)!=1
                    ws+=1
        lH,H=H,lH+2*H;lP,P=P,lP+2*P
    print(json.dumps(dict(maximum_index=10000,checked_prime_indices=len(by),proper_divisors=ds,fermat_witnesses=ws,simultaneous_prime_indices=hits)))
