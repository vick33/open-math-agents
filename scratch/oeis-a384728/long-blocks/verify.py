#!/usr/bin/env python3
from pathlib import Path
import math,re,hashlib
root=Path(__file__).resolve().parent
def read(name):return (root/name).read_text()
counts={int(n):int(w) for n,w in re.findall(r"length (\d+) states 4749455 exact_roots (\d+)",read("compact4428.txt"))}
for n,filename in [(738,"shuffle-exact-22.txt"),(1476,"block1476.txt"),(4428,"block4428.txt")]:
    assert counts[n]==int(re.search(r"exact_roots (\d+)",read(filename)).group(1))
assert counts[738]==int(re.search(r"checkpoint738 (\d+)",read("progress4428.log")).group(1))
w=counts[4428]
assert w**35 >= 2**4428*1023**11070 and 1023**11100<2**111001
assert counts[738]**49>=2**738*1023**2583 and 1023**2625<2**26251
print("Three independently matching bounded root counts; degrees 738, 1476 and 4428.")
print("Length 4428 has",len(str(w)),"digits, decimal SHA256",hashlib.sha256(str(w).encode()).hexdigest())
print("Competitor growth",math.exp(math.log(w)/4428))
print("Ratio growth lower bound",math.exp(math.log(w)/4428)/1023**(1/14))
