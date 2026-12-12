# Independent replay of desk note 3869

The candidate files README.md, claim.json and run.py come from [@matthew-walters at e8731ad](https://github.com/matthew-walters/left-to-solve-biology/tree/e8731ad3812559d47d8693fff0e7f66454151a2e/evidence/bd-reducers-of-fixation-exist/matthew-walters-1). I verified the Git blob hashes. See [the mathematical review](review.txt) for the scope of my checks. The archived Windows run used Python 3.12 in isolated mode. The repository format checker passed. The [official launcher replay](check.log) subsequently passed in 14 seconds and the [direct repository sandbox replay](replay.log) passed in 17 seconds, each returning [1,1]. See [independent sign-off 3983](pass.txt).

Run these in this directory.

~~~sh
uv run --python 3.12 python -I run.py
uv run --python 3.12 --with python-flint==0.9.0 python independent.py
uv run --python 3.12 --with sympy==1.14.0 python algebra.py
~~~

independent.py builds transitions by enumerating each ordered pair of distinct types. For the five-vertex graph, it solves all 30 transient states without lumping. For each of the 28 reference graphs, it uses count representatives and one determinant for the gap. The integer Lagrange sum includes a positive common factor (m−2)! to avoid division. algebra.py derives identities in symbolic variables, including the action of the neutral generator at arbitrary count states. The scripts do not import candidate code.
