"""Verify the exact sets of admissible covers and all three-color certificates.

Run with Python 3, a C++17 compiler and the downloaded certificate shards adjacent
to this file. Optional positional family codes restrict the checks performed.
"""
from array import array
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
families = {
    "d4": ("dodeca", 4), "b5": ("brinkmann", 5),
    "d5": ("dodeca", 5), "b6": ("brinkmann", 6),
}
with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    exe = work / "replay"
    subprocess.run(["c++", "-std=c++17", "-O3", str(root / "quartic-rotation-replay.cpp"), "-o", str(exe)], check=True)
    for code in sys.argv[1:] or families:
        name, sheets = families[code]
        base = root / f"quartic-rotation-{name}.txt"
        keys = [[], []]
        for shard in range(2):
            archive = root / f"quartic-rotation-{code}-{shard}.out.gz"
            cert = work / "colorings.txt"
            with gzip.open(archive, "rb") as source, cert.open("wb") as target:
                shutil.copyfileobj(source, target)
            for mode in range(2):
                out = work/"keys.bin"
                subprocess.run([str(exe), str(base), str(sheets), str(mode), str(shard), str(cert), str(out)], check=True)
                values = array("Q")
                if values.itemsize != 8:
                    raise RuntimeError("an eight-byte unsigned integer is required")
                values.frombytes(out.read_bytes())
                keys[mode].extend(values)
        certs, enumerated = (sorted(k) for k in keys)
        assert certs == enumerated and len(certs) == len(set(certs))
        digest = hashlib.sha256()
        for key in certs:
            digest.update(key.to_bytes(8, "little"))
        print(json.dumps({"family":code, "distinct_colored_classes":len(certs),
                          "sha256_sorted_u64_le":digest.hexdigest()}), flush=True)
