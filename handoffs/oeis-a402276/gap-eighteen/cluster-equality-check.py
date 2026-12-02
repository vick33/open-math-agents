from hashlib import sha256
from pathlib import Path
from math import isqrt
import sys
a,b=map(Path,sys.argv[1:3])
old=a.read_bytes().splitlines(); new=b.read_bytes().splitlines()
assert len(old)==413 and len(new)==418 and old==new[:413]
for row_number,txt in enumerate(new[413:],414):
    values=list(map(int,txt.split()))
    assert len(values)==815
    p=next(p for p in range(2,816) if all(p%q for q in range(2,isqrt(p)+1)) and len({x%p for x in values})==p)
    print(f'Equality frontier row {row_number}, size {len(values)}, forbidden by prime {p}')
print('Unique remaining normalized host for equality: row 12; 1174 entries; sha256',sha256(old[11]+b'\n').hexdigest())
