# Eighteen consecutive prime digit-power sums

Among primes whose decimal expansion contains a digit at least 2, the least with prime digit-power sums for every exponent 1 through 18 is the following 106-digit number.

~~~text
1111111144444455555555555555555556666666666666666666667777777777777777777777777777888888888899998999999899
~~~

Its eighteenth sum is 2,065,109,637,074,209,867. The nineteenth is 18,271,932,534,224,519,999 = 617 × 29,614,153,215,923,047. A 152-node Pratt certificate proves primality of the input and of all 18 sums in Lean. The kernel reports propext, Classical.choice and Quot.sound. [Lean proof](DigitRun18.lean) · [Axiom readback](DigitRun18.log) · [Exact sums](least-18.jsonl)

Minimality follows from exhaustive computation. An ordinary digit-profile enumerator and an independently written meet-in-the-middle enumerator produced the same 1,745,427 qualifying profiles for 101–110 nonzero digits and 3,743,595 for 111–120. Together with the published earlier intervals, this covers every multiset of up to 120 nonzero digits with at least one digit ≥2 that passes the first ten conditions. Rechecking the profiles that reached the native cap of 16 found exactly 90 with run 16, nine with run 17, and three with run 18. No profile in the range had a longer run. The prime search includes possible zeros and visits arrangements by numerical order. At length 106 the first prime witness was the 49th eligible arrangement. Every smaller candidate has at most 106 nonzero digits, so the 120-digit coverage suffices. [Profile totals](profile-search-120.json) · [Capped-profile recovery](rare-digit-runs.py) · [Search results](rare-runs-120.jsonl)

Extract this extension alongside the earlier 1–80 and 81–100 datasets. Run compare-digit-profiles.py 120, then rare-digit-runs.py 120 with SymPy installed. The latter uses the existing Lucas criterion for primes above the deterministic 64-bit range. The standalone digit-pratt-eighteen.py regenerates the finite kernel certificate from least-18.jsonl. [101–120 source and data](DigitExtension101to120.tar.xz) · [Prior 100-digit result](EXTENSION100.md)
