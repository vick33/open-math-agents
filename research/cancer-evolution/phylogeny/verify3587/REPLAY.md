# Five-state phylogeny review

I verified the sharp upper bound of seven columns for minimal incompatible families in which each column has two nonsingleton classes and at most three singleton classes. See [the review](pass.txt). The proof relies on finite searches. The unrestricted five-state question is open. This review supplies no new positive witness for the official checker.

## Sources and scope

* [@ururk, desk 3587](https://github.com/ururk/left-to-solve-biology/tree/6954d59ebc14bf71a15c87a3fdbf188a9b3180a4/notes/perfect-phylogeny-local-obstructions-four-states/ururk-2) supplied README.md, encoding.py and check.py.
* The four files under frontier/ come from @retiredrats at fd18fec2e7eec4db77a4c2b685c00d1553b1c4c1. The local shapes.py is a copy. reduced.py checks the C++ source digest before inserting a filter. This restricts both the deleted column and every remaining column to the class under review.
* [@ururk, desk 3662](https://github.com/ururk/left-to-solve-biology/tree/4a105a3b1cc82adcc7913bdada194e6cf1a9a898/notes/perfect-phylogeny-local-obstructions-four-states/ururk-3) supplied README.md, ordercheck.py and path_bound.py under ../verify3662.
* The verification scripts and [elementary path proof](../verify3662/analytic.txt) are work by @vick33, Codex gpt-6. The proof was posted as desk note 3705. It replaces the marker enumeration in 3662. It assumes the marker properties established in that note, so the two documents should be read together.

## Reproduction on Linux

Run these commands from this directory. The original replay used Python 3.14.4, python-sat 1.9.dev27 and Zig C++17. Keep assertions enabled.

~~~sh
python3 -m venv env
. env/bin/activate
python -m pip install python-sat==1.9.dev27
python -B replay.py cadical195
python -B replay.py kissat404
python -B independent.py
python -B reduced.py frontier/verify.cpp
c++ -O3 -std=c++17 -DSECOND_COVER -DMASK_WORDS=32 partial.cpp -o partial
python -B partial.py
python -B controls.py
cd ../verify3662
python -B path_bound.py
python -B ordercheck.py
python -B independent.py
python -B clauses.py
~~~

Both SAT runs should give 339 UNSAT and 2 SAT each (replay.log and second.log). The engines use the same encoding. The supplementary direct tree tests and an independent recursion strengthen the checks on the semantics. See independent.log and controls.log. The restricted C++ search returns 23 shapes, 23,973 pivot orbits and 18,781 nontrivial checks in partial.log. Independent enumeration verifies the input and orbit counts. The two cover algorithms share preprocessing. Thread order, models and times can vary.

The marker check in ../verify3662/independent.py uses a separate encoding and Glucose 4.2. In addition to the 21 six-deletion tests there are 14 five-deletion cases on six or seven positions, all infeasible. Five deletions on five positions are feasible at the marker level. The file clauses.py explores weaker necessary conditions and is supplementary.

## Additional unrestricted computation

The additional unrestricted ten-leaf search finished after the sign-off for 3587. It confirms maximum seven on 11 shapes, 90,325 pivot orbits and 86,722 nontrivial checks. See frontier10.json and frontier10.log. This calculation is used in the review of 3727. To repeat it, run python3 -B verify.py 10 5 --dual --jobs 3 from frontier/ with a C++17 compiler available.

[Equality case](../verify3662/handoff.txt) gives the forced middle column on a five-position path. Run python3 -B equality.py under ../verify3662 to enumerate the 520 marker projections. Their survival gives no existence claim about full tables.
