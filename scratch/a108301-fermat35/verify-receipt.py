from decimal import Decimal, localcontext
import json
from pathlib import Path
import sys

p = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('fermat-digit-stream-n35.json')
r = json.loads(p.read_text(encoding='utf-8'))
assert r['n'] == 35
exponent = 1 << r['n']
with localcontext() as ctx:
    ctx.prec = 120
    x = Decimal(exponent)*Decimal(2).log10()
    width = int(x)+1
    lead = int(Decimal(10)**(x-int(x)+31))
assert width == r['digits'] == 10343311892
assert str(lead) == r['leading'] == '86013834471051456051919251434241'
assert (pow(2,exponent,10**32)+1)%(10**32) == int(r['trailing'])
for q in (1000000007,1000000009):
    assert (pow(2,exponent,q)+1)%q == r['residues'][str(q)]
counts = r['histogram']
assert len(counts)==10 and all(isinstance(k,int) and k>=0 for k in counts)
assert sum(counts)==width
total = sum(d*n for d,n in enumerate(counts))
assert total==r['digit_sum']==46544510552
assert total%9==(pow(2,exponent,9)+1)%9
assert total==2**3*181*32143999 and r['least_factor']==2 and r['prime'] is False
print('n=35',width,total,'composite')

