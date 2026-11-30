"""Replay the numerical range proof using Lean from a pinned Lake environment."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Checkout containing the statement and R2")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    source = Path(__file__).with_name("A369615Finite.lean").read_text(encoding="utf-8")
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        parser.error("run this command under 'lake env' in the pinned Formal Conjectures checkout")

    sections = re.split(r"^-- (NUMERICAL CHECKER|EXPONENT RANGE \d+|COVERAGE|CERTIFICATE SOUNDNESS)\n",
                        source, flags=re.MULTILINE)
    parts = dict(zip(sections[1::2], sections[2::2]))
    ranges = [name for name in parts if name.startswith("EXPONENT RANGE")]
    if len(ranges) != 50:
        raise ValueError(f"Expected 50 exponent ranges, found {len(ranges)}")

    with tempfile.TemporaryDirectory(prefix="a369615-") as directory:
        root = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.environ["LEAN_PATH"])

        def check(name, text):
            path = root.joinpath(*name.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
            cmd = [lean, "-j1", "-R", root, "-o", path.with_suffix(".olean"), path]
            result = subprocess.run(cmd, env=env, text=True, capture_output=True)
            if result.returncode:
                raise RuntimeError(f"{name} failed\n{result.stdout}{result.stderr}")
            print(f"Checked {name}", flush=True)
            return result.stdout

        def module(imports, body):
            return "".join(f"import {name}\n" for name in imports) + "\nnamespace A369615\n\n" + body + "\nend A369615\n"

        statement = "OMAStatements.S_oeis_a369615"
        reduction = "OMAReductions.R_oeis_a369615_R2"
        check(statement, (checkout / "statements/oeis-a369615.lean").read_text(encoding="utf-8"))
        check(reduction, (checkout / "reductions/oeis-a369615.R2.lean").read_text(encoding="utf-8"))
        numbers = "A369615.Numbers"
        check(numbers, module(["Mathlib.Data.Nat.Prime.Defs"], parts["NUMERICAL CHECKER"]))
        names = []
        for label in ranges:
            name = "A369615.Span" + label.split()[-1]
            check(name, module([numbers], parts[label]))
            names.append(name)
        check("A369615.All", module(names, parts["COVERAGE"]))
        final = f"import {reduction}\nimport A369615.All\n\nnamespace A369615\n\n" + parts["CERTIFICATE SOUNDNESS"]
        final += "\n#print axioms OMA.solution\n#print axioms A369615.gap\n"
        audit = check("A369615.Final", final)
        for theorem in ("OMA.solution", "A369615.gap"):
            match = re.search(r"'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]", audit)
            if not match or set(match.group(1).split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(audit)
        print(audit, end="")


if __name__ == "__main__":
    main()
