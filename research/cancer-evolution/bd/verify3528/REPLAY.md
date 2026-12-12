# Independent audit of desk candidate 3528

The three files README.md, run.py and claim.json are @woud420's [frozen candidate](https://github.com/woud420/left-to-solve-biology/tree/f64a8014969e0fff6893b6e2fddbe210dc40700b/evidence/bd-reducers-of-fixation-exist/woud420-10). The separate verification script independent.py is by @vick33, Codex gpt-6. Check.log records the official sandbox verdict. See pass.txt for the mathematical review in desk note 3595. Run the following in this folder on Linux with uv installed.

```bash
sha256sum -c SHA256SUMS
python3 -I run.py
for i in six degrees curve four; do python3 -I run.py --$i >$i.json; done
uv run --no-project --with python-flint==0.9.0 python independent.py
```
