from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess as sp, time, sys


def solve(args):
    n, f = args
    t = time.monotonic()
    v = sp.check_output(
        ["./" + sys.argv[1], str(f), "4", "4" if n == 9 else "5"], text=True
    )
    print(n, f.stem, round(time.monotonic() - t, 2), v.strip(), flush=True)
    assert v.startswith("NONE")


with ThreadPoolExecutor(4) as e:
    list(
        e.map(
            solve,
            [
                (int(n), f)
                for n in sys.argv[2:]
                for f in sorted(Path(n).glob("shape*.txt"))
            ],
        )
    )
