"""Write or verify portable little-endian uint16 transfer and denominator vectors."""
from pathlib import Path
import array,hashlib,itertools,json,sys
chunk=4194304
expected={"series":(40133120,"720daaaaeb0683bd46528ad6b058b0057fb89c58d35ee44d78bc1935d7284256"),
          "denominator":(20066493,"e03b9a444ec3718a951118cfbafc79c1886140313c1d8e0e32d3b86267450cbd")}
def pack(kind,path,out):
    info=[];asc=hashlib.sha256();count=0
    with path.open("rb") as src:
        while True:
            data=list(itertools.islice(src,chunk))
            if not data:break
            raw=b"".join(data); asc.update(raw)
            vals=array.array("H",map(int,data))
            assert vals.itemsize==2 and max(vals)<65521
            if sys.byteorder!="little": vals.byteswap()
            name=f"k14-{kind}-{len(info):02}.u16"
            body=vals.tobytes();(out/name).write_bytes(body)
            info.append({"file":name,"terms":len(vals),"sha256":hashlib.sha256(body).hexdigest()});count+=len(vals)
        assert (count,asc.hexdigest())==expected[kind]
    return {"terms":count,"ascii_sha256":asc.hexdigest(),"chunks":info}
def verify(out,write=False):
    meta=json.loads((out/"k14-manifest.json").read_text())
    for k,item in meta.items():
        count=0;h=hashlib.sha256()
        target=(out/("k14-"+k+".txt")).open("wb") if write else None
        try:
            for j,row in enumerate(item["chunks"]):
                assert row["file"]==f"k14-{k}-{j:02}.u16"
                buf=(out/row["file"]).read_bytes()
                assert hashlib.sha256(buf).hexdigest()==row["sha256"]
                vals=array.array("H");vals.frombytes(buf)
                if sys.byteorder!="little":vals.byteswap()
                assert len(vals)==row["terms"] and max(vals)<65521;count+=len(vals)
                for i in range(0,len(vals),65536):
                    text=("\n".join(map(str,vals[i:i+65536]))+"\n").encode("ascii")
                    h.update(text)
                    if target:target.write(text)
        finally:
            if target:target.close()
        assert (count,h.hexdigest())==expected[k] and (count,h.hexdigest())==(item["terms"],item["ascii_sha256"])
    assert set(meta)==set(expected)
    print("Both vectors exactly reproduce the independently checked ASCII digests.")
if __name__=="__main__":
    if sys.argv[1]=="pack":
        out=Path(sys.argv[4]);out.mkdir(exist_ok=True)
        meta={k:pack(k,Path(p),out) for k,p in zip(expected,sys.argv[2:4])}
        (out/"k14-manifest.json").write_text(json.dumps(meta,indent=2)+"\n")
        verify(out)
    else:
        verify(Path(sys.argv[2]),sys.argv[1]=="unpack")
