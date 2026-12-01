from pathlib import Path
import runpy,subprocess,hashlib,sys,json,time,random
root=Path(__file__).parent
kind=sys.argv[1]
def direct(k):
    x=1;mask=(1<<k)-1
    for j in range(k-1):x=(x+(x*x << (j+1)))&mask
    return x
def gp(k):
    program=sys.argv[2]
    cmd=f'printf("%x\\n",lift(log(5+O(2^{k+2}))/4));quit()\n'
    r=subprocess.run([program,"-q","-f","-s","256000000"],input=cmd,check=True,capture_output=True,text=True)
    s=r.stdout.strip()
    if not s or any(c not in "0123456789abcdefABCDEF" for c in s):raise ValueError(r.stderr[:250])
    return int(s,16)
def code(k):return fun(k)
if kind=="rational":fun=runpy.run_path(str(root/"gaston-digit-log-rational-retry.py"))["rational_digit_log"]
elif kind=="pari":fun=gp
else:raise ValueError(kind)
def digest(value,k):return hashlib.sha256(value.to_bytes((k+7)//8,"little")).hexdigest()
for k in list(range(2,115))+[257,512,1025,2048]:
    assert fun(k)==direct(k),k
rows=[]
for k in [4096,32768,131072,200000]:
    start=time.monotonic();c=fun(k+2); words=[]
    for n in [max(200001,k+1),10**6,10**12,10**100+2026]:
        w=((c*pow(5,n,1<<(k+2)))%(1<<(k+2)))//4
        words.append(dict(n=str(n),ones=w.bit_count(),sha256=digest(w,k)))
    row=dict(width=k,coefficient_sha256=digest(c,k+2),words=words,seconds=round(time.monotonic()-start,3))
    rows.append(row);print(k,row["coefficient_sha256"],row["seconds"],flush=True)
(root/("power-log-"+kind+".json")).write_text(json.dumps(rows,indent=2))
