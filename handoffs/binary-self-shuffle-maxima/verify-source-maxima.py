import pathlib,re,sys
D=pathlib.Path(sys.argv[1])
def read(files):
    out={}
    for filename in files:
        for line in (D/filename).read_text().splitlines():
            fields=line.split()
            if fields and fields[0]=="n":
                n,v,u,ties,total=map(int,fields[1::2])
                if n in out: assert out[n]==(v,u,ties,total)
                assert 0<total<=(1<<(n-1))*v<2**64
                out[n]=(v,u,ties,total)
    return out
a=read(["shuffle-source-maxima.log","shuffle-source-max23.log","shuffle-source-max25.log"])
b=read(["shuffle-source-dag.log","shuffle-source-dag23.log","shuffle-source-dag25.log"])
assert all(a[n]==b[n] for n in range(13,26))
assert [a[n][0] for n in range(13,18)]==[50176,148042,442325,1373070,3954113]
rows=["n\tmaximum\tmaximizing_root\tmaximizers_starting_zero\tincidences_starting_zero"]
for n in range(13,26):
    v,u,k,t=a[n];word=format(u,"0"+str(n)+"b")[::-1]
    rows.append(f"{n}\t{v}\t{word}\t{k}\t{t}")
(D/"source-maxima.tsv").write_text("\n".join(rows)+"\n",encoding="ascii")
print("\n".join(rows[-8:]))
