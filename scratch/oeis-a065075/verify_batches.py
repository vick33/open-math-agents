"""Replay the finite certificate with bounded memory, using the pinned Lean project.

From the fork root run
    python3 scratch/oeis-a065075/verify_batches.py /path/to/formal-conjectures

The formal-conjectures checkout must have its pinned Mathlib cache. Each generated
batch is kernel checked in its own Lean process. The last check assembles those
proofs into the original reduction's exact H1 and audits its axioms.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GROUPS = range(101, 2001, 100)
REDUCTION = ROOT / "reductions/oeis-a065075.R1.lean"
STATEMENT = ROOT / "statements/oeis-a065075.lean"
CASE = re.compile(r"  \| (\d+), _, h => ⟨⟨(\d+), by decide⟩, ⟨(\d+), by decide⟩,")


def checked_sources():
    parent = REDUCTION.read_text()
    assert sha256(REDUCTION.read_bytes()).hexdigest() == "605bfa33024a2cf9bd7bcf9faf7322413b6f0fc0a907d5dabf720b26ec8510bb"
    definitions = ""
    for start, end in (("private def fastDigit", "private def quotientSum"),
                       ("private def visit", "private theorem offset_first"),
                       ("private def coverageCheck", "theorem coverageCheck_sound")):
        definitions += parent[parent.index(start):parent.index(end)] + "\n"
    definitions += "private def Row (m : ℕ) : Prop := ∃ h : Fin 223, ∃ f : Fin 263, coverageCheck m h.val f.val = true\n"
    source = (HERE / "A065075Finite.lean").read_text()
    for start in GROUPS:
        section = source.split("private theorem g" + str(start) + " :", 1)[1].split("| r+100,", 1)[0]
        rows = {start + int(r): (int(h), int(f)) for r, h, f in CASE.findall(section)}
        assert sorted(rows) == [m for m in range(start, start + 100) if m % 3]
        out = ("import Mathlib.Data.Nat.Digits.Lemmas\nset_option Elab.async false\n"
               "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n" + definitions)
        for m, (h, f) in rows.items():
            out += f"private theorem row{m} : Row {m} := ⟨⟨{h}, by decide⟩, ⟨{f}, by decide⟩, by decide +kernel⟩\n#print axioms row{m}\n"
        out += f"\ntheorem OMA.Digit65.g{start} : (r : ℕ) → r < 100 → ({start}+r)%3≠0 → Row ({start}+r)\n"
        for r in range(100):
            m = start + r
            proof = f"row{m}" if m in rows else "by omega"
            out += f"  | {r}, _, h => {proof}\n"
        out += f"  | r+100, hr, _ => by omega\n#print axioms OMA.Digit65.g{start}\n"
        yield f"Rows{start}", out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("--jobs", type=int, default=1, help="number of simultaneous small batch checks")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    fc = args.formal_conjectures.resolve()
    with tempfile.TemporaryDirectory(prefix="a065075-") as name:
        work = Path(name)
        env = dict(os.environ)
        lake = shutil.which("lake")
        if lake is None:
            parser.error("lake must be on PATH")
        for key in ("LEAN_PATH", "PATH"):
            value = subprocess.check_output([lake, "env", "printenv", key], cwd=fc, text=True).strip()
            env[key] = str(work) + os.pathsep + value if key == "LEAN_PATH" else value
        lean = shutil.which("lean", path=env["PATH"])
        if lean is None:
            parser.error("the pinned Lean executable could not be found")

        def compile_module(mod, content):
            file = work / (mod.replace(".", "/") + ".lean")
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(content, encoding="utf-8")
            command = [lean, "-j2", "-R", str(work), "-o", str(file.with_suffix(".olean")), str(file)]
            result = subprocess.run(command, cwd=fc, env=env, capture_output=True, text=True)
            if result.returncode:
                raise RuntimeError(mod + "\n" + result.stdout + result.stderr)
            print("Kernel checked", mod, flush=True)
            return result.stdout

        compile_module("OMAStatements.S_oeis_a065075", STATEMENT.read_text())
        compile_module("OMAReductions.R_oeis_a065075_R1", REDUCTION.read_text())
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = [pool.submit(compile_module, mod, text) for mod, text in checked_sources()]
            for task in tasks:
                task.result()
        audit = compile_module("BatchBridge", (HERE / "BatchBridge.lean").read_text())
        report = re.search(r"'OMA.A065075Modular.finite_coverage' depends on axioms: \[([^\]]*)\]", audit)
        if report is None or not set(report[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError("Unexpected axiom audit\n" + audit)
        print(report[0])


if __name__ == "__main__":
    main()
