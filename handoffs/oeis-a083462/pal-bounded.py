"""Check all small exponents, the recorded large intervals, and the bounded greedy sequence."""
from pathlib import Path
import json
root = Path(__file__).parent
records = []
used = set()
pairs = []
for n in range(1001):
    matches = []
    for e in range(128):
        m = (1 << e) + n
        if str(m) == str(m)[::-1]:
            matches.append(e)
            pairs.append((n,e))
    choices = sorted(set(matches)-used)
    if choices:
        e = choices[0]
        used.add(e)
        records.append([n,e,(1<<e)+n])
expected = [0,1,2,3,6,12,13,16,18,20,23,33,36,55,59,64,77,87,118,137,230,545,610,750,825]
assert [r[0] for r in records] == expected
assert all(e<67 for n,e in pairs)
ranges = [(128,10**9),(10**9+1,10**11)]
if (root/f"pal-forward-{10**11+1}-{10**12}.json").exists() and (root/f"pal-back-{10**11+1}-{10**12}.json").exists():
    ranges.append((10**11+1,10**12))
for mode in ("forward","back"):
    for a,b in ranges:
        result=json.loads((root/f"pal-{mode}-{a}-{b}.json").read_text())
        assert (result["mode"],result["first"],result["last"],result["count"])==(mode,a,b,b-a+1)
        rows=result["rows"]
        assert rows[0]["first"]==a and rows[-1]["last"]==b
        assert all(x["last"]+1==y["first"] for x,y in zip(rows,rows[1:]))
        assert all(r["first"]<=r["last"] and r["hits"]==[] for r in rows)
out={"through_exponent":ranges[-1][1],"raw_small_pairs":len(pairs),"greatest_hit_exponent":max(e for _,e in pairs),"greedy_terms":records}
(root/"pal-bounded-summary.json").write_text(json.dumps(out,indent=2))
print(out)
