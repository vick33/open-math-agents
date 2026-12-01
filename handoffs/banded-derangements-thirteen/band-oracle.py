import itertools, os, subprocess, sys
from pathlib import Path
prog=sys.argv[1]
env=dict(os.environ,OMP_NUM_THREADS="1")
for k in range(1,11):
    path=Path(f"band-k{k}-brute.txt")
    subprocess.run(["./"+prog,str(k),"10",str(path)],check=True,env=env,stderr=subprocess.DEVNULL)
    got=list(map(int,path.read_text().split()))
    exp=[]
    for n in range(10):
        exp.append(sum(all(0<abs(i-j)<=k for i,j in enumerate(p)) for p in itertools.permutations(range(n)))%65521)
    assert got==exp,(k,got,exp)
print("passed all 100 width/size cases against literal permutation counts",flush=True)
