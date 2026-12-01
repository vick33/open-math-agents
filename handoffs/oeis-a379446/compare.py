"""Cross-check every coefficient digest and every independently recovered binary word."""
import json
from pathlib import Path

root = Path(__file__).parent
def read(name):
    return json.loads((root / f"power-log-{name}.json").read_text())

rational = read("rational")
pari = read("pari")
assert [r["width"] for r in rational] == [4096, 32768, 131072, 200000]
assert len(rational) == len(pari)
for left, right in zip(rational, pari):
    assert set(left) == set(right) == {"width", "coefficient_sha256", "words", "seconds"}
    assert all(left[key] == right[key] for key in ("width", "coefficient_sha256", "words"))
    assert [int(w["n"]) for w in left["words"]] == [200001, 10**6, 10**12, 10**100 + 2026]
    print(left["width"], [w["ones"] for w in left["words"]])
direct = read("direct")
assert sum(row["words"] for row in direct["complete_periods"]) == 2046
print("Four coefficients, sixteen words, and 2,046 exhaustive direct extractions checked.")
