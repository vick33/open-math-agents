from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json, os, runpy, subprocess, sys
root=Path(__file__).parent.resolve()
scaled=runpy.run_path(str(root/"beauty-power-enclosure.py"))["scaled_power"]
def independent_seed(e):
    l=u=1;s=0
    for bit in bin(e)[2:]:
        factor=2 if bit=="1" else 1
        l=l*l*factor;u=u*u*factor;s*=2
        k=max(0,len(str(u))-80)
        if k:
            div=10**k;l//=div;u=-(-u//div);s+=k
    return l,u,s
mode=sys.argv[1]
low=int(sys.argv[2]);last=int(sys.argv[3]);p=int(sys.argv[4])
assert mode in ("back","forward") and 128<=low<=last and 1<=p<=16
tag=f"pal-{mode}-{low}-{last}"
def execute(a,b):
    e=b if mode=="back" else a
    l,u,s=(independent_seed(e) if mode=="back" else scaled(e,70))
    shift=len(str(l))-34
    assert shift>=0
    div=10**shift;l//=div;u=-(-u//div);s+=shift
    cmd=[str(root/"pal-outer-scan"),mode,a,b,l,u,s,pow(2,e,10**16)]
    r=subprocess.run(list(map(str,cmd)),check=True,capture_output=True,text=True)
    records=r.stdout.strip().splitlines();fields=records[-1].split()
    assert fields[:4]==["DONE",str(a),str(b),mode]
    hits=[list(map(int,result.split()[1:])) for result in records[:-1]]
    assert len(hits)==int(fields[5]) and all(a<=e<=b and 0<=off<=1000 for e,off in hits)
    return dict(first=a,last=b,ambiguities=int(fields[4]),hits=hits)
with ThreadPoolExecutor(p) as pool:
    step=(last-low+1+p-1)//p
    futures=[pool.submit(execute,a,min(last,a+step-1)) for a in range(low,last+1,step)]
    rows=[f.result() for f in futures]
assert rows[0]["first"]==low and rows[-1]["last"]==last
assert all(x["last"]+1==y["first"] for x,y in zip(rows,rows[1:]))
out=dict(mode=mode,first=low,last=last,count=last-low+1,rows=rows)
(root/(tag+".json")).write_text(json.dumps(out,indent=2))
print(tag,"count",out["count"],"ambiguous",sum(r["ambiguities"] for r in rows),"hits",sum((r["hits"] for r in rows),[]))
