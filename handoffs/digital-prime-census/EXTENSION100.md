# Seventeen successive prime digit-power sums

Among primes containing a decimal digit at least 2, the least one with prime digit-power sums for every exponent 1 through 17 is

~~~text
11111111111111111111122223333334444444444444444444444444444444444455555555555777777778778889
~~~

It has 92 digits. Its seventeenth sum is 28,019,680,499,050,733. The eighteenth sum is 238,480,734,491,210,713, divisible by 29. The Lean proof checks the input prime, its sums, the primality witnesses and the eighteenth obstruction. It uses 411 Pratt nodes, including base cases. Minimality uses exhaustive computation. [Lean witness](DigitRunWitnesses.lean) · [Axiom readback](DigitRunWitnesses.log) · [All sums](least-runs-100.jsonl)

The ordinary digit-profile enumeration and the independently implemented meet-in-the-middle search agreed on all 424,687 profiles with 81–90 nonzero digits and all 873,330 with 91–100 nonzero digits passing the first ten primality requirements. The previous archive covers 1–80. The postprocessor tests further exponents for every survivor, including runs above the native scorer's cutoff of 16. For a required run it searches the decimal arrangements by length and increasing numerical value, also allowing zeros. The 92-digit witness bounds the maximum number of nonzero digits required to exclude any smaller candidate. The first prime at its length was the eleventh eligible arrangement examined by that search. [Original 80-digit package](README.md) · [Interval counts](profile-search-100.json) · [Extension data and code](DigitExtension81to100.tar.xz)

Unpack the original DigitCensus.tar.xz and this extension into one directory. The supplied compare-digit-profiles.py verifies the interval coverage and equality of the two sets of profiles. The digit-run-first.py script consumes the primary tables, and digit-pratt-witnesses.py regenerates the Lean certificates. The original signed state containing the sixteen-power .lean file remains available. [Original sixteen-power proof](https://github.com/vick33/open-math-agents/blob/0069c008152ca4492de3256a5d22e92d2c765156/handoffs/digital-prime-census/DigitRunWitnesses.lean)
