"""Cross-check complete A244266 index lists and the earliest width-eleven window."""
from pathlib import Path
import runpy
tools = runpy.run_path(str(Path(__file__).with_name("verify-prime-windows.py")))
base = tools["base"]

def load_receipt(name):
    lines = (base / name).read_text().splitlines()
    heading, rows, indices = lines[0], lines[1:-1], lines[-1]
    assert heading == "prime_limit 1000000000000 prime_count 37607912018"
    return [tuple(map(int, tools["record"].fullmatch(r).groups())) for r in rows], list(map(int, indices.split()[1:]))

def main():
    tools["main"]()
    logs = ["prime-window-trillion-30.log", "prime-window-trillion-31.log"]
    full = ["prime-window-all-trillion-30.log", "prime-window-indices-1000000000000.log"]
    for a,b in (logs,full):
        assert (base/a).read_bytes() == (base/b).read_bytes()
    rows, indices = load_receipt(full[0])
    earlier, truncated = load_receipt(logs[0])
    assert earlier == rows and indices[:len(truncated)] == truncated
    assert [r[:2] for r in rows] == list(enumerate(
        [37607912017,12402304786,2747283704,419964691,50094524,4935459,412784,29768,1871,111,6],1))
    assert len(indices) == 29768 and sorted(set(indices)) == indices
    ref = tools["census"]((base/"prime-window-indices-100000000000.log").read_text().splitlines())[2]
    assert [n for n in indices if n+7<=4118054813] == ref
    assert [tuple(map(int,l.split())) for l in (base/"width8-indices.txt").read_text().splitlines()] == list(enumerate(indices,1))
    first_rank, lo, hi = rows[-1][2:]
    assert tools["prime_count"](lo-1)+1 == first_rank == 5592863227
    primes = [n for n in range(lo,hi+1) if tools["factors"](n)==[n]]
    assert len(primes) == 11 and (primes[0],primes[-1]) == (137602096979,137602097363)
    sums={p+q for p in primes for q in primes}
    assert len(sums)==44 and all(len(tools["factors"](n))==len(set(tools["factors"](n))) for n in sums)
    print("Both complete 29,768-term tables agree. Independently verified earliest width-eleven rank and all 44 distinct sums.")

if __name__=="__main__":
    main()

