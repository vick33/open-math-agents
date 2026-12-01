import gzip,json,sys
from pathlib import Path
maximum=int(sys.argv[1])
d=Path(__file__).parent
records={}
for name in sys.argv[2:]:
    with gzip.open(name,"rt") as src:
        for record in json.load(src):
            h=record["h"]
            assert h not in records
            records[h]=record
lines=(d/"three-factor-100b.txt").read_text().splitlines()
start=next(i for i,v in enumerate(lines) if v.startswith("cut 100000000000 "))
for line in lines[start+1:]:
    h,frequency,m,index=map(int,line.split())
    records[h]=dict(h=h,m=str(m),lower_index=index,frequency_up_to_100b=frequency)
rows=[records[i] for i in range(1,maximum+1)]
out=d/f"gap-witnesses-{maximum}.json.gz"
with out.open("wb") as target,gzip.GzipFile(filename="",fileobj=target,mode="wb",mtime=0) as writer:
    writer.write(json.dumps(rows,sort_keys=True,separators=(",",":")).encode())
print(len(rows),"gap witnesses;",max(len(r["m"]) for r in rows),"maximum decimal length",flush=True)
