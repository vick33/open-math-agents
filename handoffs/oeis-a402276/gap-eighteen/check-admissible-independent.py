import itertools,math,os,random,subprocess,tempfile
from pathlib import Path
w=Path(__file__).parent
rng=random.Random(399821)
def admissible(h):
    return all(len(set(x%p for x in h))<p for p in range(2,len(h)+1)
               if all(p%d for d in range(2,math.isqrt(p)+1)))
pos=neg=0
with tempfile.TemporaryDirectory() as work:
    f=Path(work)/"test.txt"
    for j in range(250):
        n=rng.randrange(7,16);goal=rng.randrange(n//2+1,n+1);gap=rng.choice([4,6,8])
        h=[rng.randrange(4)]
        for _ in range(n-1):h.append(h[-1]+rng.randint(1,gap//2)*2)
        truth=any(all(b-a<=gap for a,b in zip(z,z[1:])) and admissible(z) for z in itertools.combinations(h,goal))
        f.write_text(" ".join(map(str,h))+"\n")
        receipt=subprocess.check_output([w/"admissible-independent",f,str(gap),str(goal),str(gap)],text=True,env=dict(os.environ,OMP_NUM_THREADS="1"))
        seen=int(receipt.split(" positive ")[1].split()[0])>0
        if truth!=seen:raise ValueError((h,goal,gap,truth,receipt))
        pos+=truth;neg+=not truth
print("brute force agreement",pos,"positive",neg,"negative")
