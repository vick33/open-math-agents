from pathlib import Path
w=Path(__file__).parent
def read(name):
    result=[]
    for line in (w/name).read_text().splitlines():
        p=line.split()
        record=dict(zip(p[::2],map(int,p[1::2])))
        assert record["first_cut"]==record["last_cut"] and record["ties"]==1
        result.append((record["x"],record["minimum"],record["first_cut"]))
    return result
a=read("threshold-full-scan.log")
assert [x for x,s,p in a]==[10**k for k in range(5,13)]
assert a==read("threshold-quotients.log")
for r in a:print(*r)

