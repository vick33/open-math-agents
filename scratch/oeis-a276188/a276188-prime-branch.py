"""Certify exclusions from the simultaneous Pell-prime branch by PARI/GMP."""
import subprocess,sys
from pathlib import Path
here=Path(__file__).parent
gp=here/'pari-local/lib/usr/bin/gp'
if not gp.exists():gp='gp'

def run(lo,hi):
    program=r"""
wheel=prod(i=1,9592,prime(i));
test(n,h,p) = {
  my(v,d);
  for(c=0,1,v=if(c,p,h);d=gcd(v,wheel);
    if(d>1 && d<v,print(n," ",c," d ",d);return()));
  forprime(a=2,23,for(c=0,1,v=if(c,p,h);
    if(a<v && lift(Mod(a,v)^(v-1))!=1,print(n," ",c," w ",a);return())));
  print(n," - both 0");
}
{
 my(h=1,p=0,hn);
 for(n=1,HI, hn=h+2*p;p=h+p;h=hn;
   if(n>=LO && n>2 && isprime(n),test(n,h,p)));
}
""".replace('LO',str(lo)).replace('HI',str(hi))
    code=subprocess.run([gp,'-q','-f','-s','32M'],input=program,text=True).returncode
    if code:raise RuntimeError(code)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
