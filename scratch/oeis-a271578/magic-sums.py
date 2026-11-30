"""Generate and independently validate prime magic-square certificates."""
from pathlib import Path
import collections, importlib.util,itertools,json,math,random,sys,time
d=Path(__file__).parent
def read(name):
    sp=importlib.util.spec_from_file_location(name,d/(name+".py"));m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);return m
mask_fun=read("gaston-shift-masks").shift_masks
verify=read("beauty-magic-verifier").valid_prime_square
upper=int(sys.argv[1]) if len(sys.argv)>1 else 10000
prime=bytearray([1])*(upper+250);prime[:2]=bytes(2)
for p in range(2,math.isqrt(len(prime)-1)+1):
    if prime[p]: prime[p*p::p]=bytes((len(prime)-1-p*p)//p+1)
canonical=tuple((a,b,c,e) for a,b,c,e in itertools.product(range(4),repeat=4) if len({a,b,c,e})==4 and (a==0)+(b==1)+(c==2)+(e==3)==1 and (a==3)+(b==2)+(c==1)+(e==0)==1)
perm=mask_fun();assert sorted(canonical)==sorted(perm)
masks=[tuple(4*i+j for i,j in enumerate(mask)) for mask in perm]
partitions=[P for P in itertools.combinations(masks,4) if len(set(itertools.chain(*P)))==16]
seed=(3,7,43,67,31,61,17,11,73,23,19,5,13,29,41,37)
assert verify(seed,120)
found={}; seeds=[seed];seen={seed};rng=random.Random(152);tic=time.monotonic()
def add(x,t):
    if 154<=t<=upper and t not in found:
        assert verify(x,t); found[t]=x
def shifts(x,mask,high):
    values=[x[i] for i in mask]
    return [z for z in range(3-min(values),high+1,2) if all(prime[y+z] for y in values)]
# Generate different bases from the published witness through prime-preserving single masks.
seed_file=d/"magic-seeds.txt"
if seed_file.exists():
    for line in seed_file.read_text().splitlines():
        total,*cells=map(int,line.split()); cells=tuple(cells)
        assert verify(cells,total)
        if cells not in seen:
            seeds.append(cells);seen.add(cells);add(cells,total)
for x in seeds:
    s=sum(x[:4])
    for mask in masks:
        for delta in shifts(x,mask,min(300-s,64)):
            if delta==0: continue
            y=list(x)
            for i in mask:y[i]+=delta
            y=tuple(y)
            if len(set(y))!=16 or y in seen: continue
            seen.add(y);add(y,s+delta)
            if len(seeds)<3000:seeds.append(y)
    if len(seeds)>=3000:break
rng.shuffle(seeds)
# For each partition the four shifts are independent for primality. Recover
# representatives by trying pair-sum decompositions, then enforce distinct entries.
missing=set(range(154,upper+1,2))-found.keys()
for x in seeds:
    s=sum(x[:4])
    for P in partitions:
        if not missing: break
        cap=max(missing)-s+200
        ss=[shifts(x,z,cap) for z in P]
        buckets=[]
        for a,b in ((0,1),(2,3)):
            by={}
            for v,w in itertools.product(ss[a],ss[b]):by.setdefault(v+w,[]).append((v,w))
            buckets.append(by)
        left,right=buckets
        if not left or not right:continue
        for t in list(missing):
            target=t-s
            success=False
            for u,ab in left.items():
                cd=right.get(target-u)
                if cd is None:continue
                for a,b in ab:
                    if success:break
                    for c,e in cd:
                        y=list(x)
                        for mask,shift in zip(P,(a,b,c,e)):
                            for i in mask:y[i]+=shift
                        if len(set(y))==16:
                            add(tuple(y),t);success=True;break
                if success:break
            if success:missing.remove(t)
    if not missing or time.monotonic()-tic>85:break
out={"limit":upper,"seed_count":len(seeds),"partitions":len(partitions),"missing":sorted(missing),"certificates":dict(sorted(found.items()))}
(d/("magic-witnesses-"+str(upper)+".json")).write_text(json.dumps(out,separators=(",",":")))
print(json.dumps({"covered":len(found),"missing":len(missing),"first_gaps":sorted(missing)[:80],"seconds":round(time.monotonic()-tic,2)}))
