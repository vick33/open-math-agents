"""Independently verify one explicit prime magic square per even sum."""
import hashlib, json, math, sys
from pathlib import Path
src=Path(sys.argv[1]);raw=src.read_bytes();data=json.loads(raw);top=data["limit"]
p=bytearray([1])*(top+1);p[0:2]=bytes(2)
for d in range(2,math.isqrt(top)+1):
    if p[d]:p[d*d::d]=bytes((top-d*d)//d+1)
keys={int(k) for k in data["certificates"]}
assert not data["missing"] and keys==set(range(154,top+1,2))
for k,vs in data["certificates"].items():
    s=int(k);assert len(vs)==len(set(vs))==16 and all(type(x) is int and 2<=x<s and p[x] for x in vs)
    rows=[vs[4*i:4*i+4] for i in range(4)]
    lines=rows+list(zip(*rows))+[[rows[i][i] for i in range(4)],[rows[i][3-i] for i in range(4)]]
    assert all(sum(line)==s for line in lines)
print(json.dumps({"max_sum":top,"count":len(keys),"sha256":hashlib.sha256(raw).hexdigest()}))
