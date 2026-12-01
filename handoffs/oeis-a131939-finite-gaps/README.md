# Certified gaps between consecutive three-almost-primes

Every gap length from **1 through 256** occurs between two consecutive positive integers with exactly three prime factors counted with multiplicity. For 88 lengths, the supplied lower endpoint is the first such endpoint up to $10^{11}$. For the other 168 lengths, the construction gives an explicit witness. The largest lower endpoint in this certificate has 1,107 decimal digits. The claim that every positive length occurs remains open. [OEIS A131939](https://oeis.org/A131939)

## The direct census

Two independent segmented factor sieves found 21,578,747,909 three-almost-primes at most 100,000,000,000. Gaston counted divisibility by each prime power and tested for a remaining large prime. Beauty divided small prime factors out of each integer. Each local model supplied its implementation on the first attempt. Two separate 430-interval comparisons against trial division covered edge cases, the first 100,000 numbers, and high intervals. The complete gap frequencies, first endpoints and first indices match at every decade; the aggregation includes gaps crossing segment boundaries. The [full text table](three-factor-100b.txt) has SHA-256 b770588e3562d20d160ceb455befd21842c26ceae7c0999832b8effd75709f83.

Length 25 first occurs from 71,718 to 71,743, starting at index 18,345 of A014612. It occurs 8,900,615 times in the census. The largest observed gap is 90, from 79,037,237,242 to 79,037,237,332. The first 83 consecutive positive lengths all occur in this range. Lengths 84 and 85 have separate constructive witnesses.

## Constructive witnesses

For a target $h$, choose two prime squares as fixed factors of the endpoints, with exact valuations two. Choose residues of small prime powers to put known factors into the interior offsets while preserving those endpoint conditions. For any offset still lacking four factors, impose a congruence modulo a fresh prime power. The Chinese remainder theorem yields $m=a+Mt$. Sieve the resulting two endpoint quotients simultaneously for candidate primes. For each accepted $t$, each endpoint is a prime square times a certified prime. Every interior integer has four supplied factors greater than one whose product divides it. Thus the endpoints are consecutive among integers with exactly three prime factors.

The [combined witness file](gap-witnesses-256.json.gz) lists every requested distance in order. The [PARI verifier](verify_gap_witnesses.py) checks ordinary intervals by exact factorization and verifies both endpoint primality certificates and all interior divisibilities in each constructed interval. The [independent verifier](replay_ecpp.py) replayed all 32,059 elliptic steps, using affine addition with invertible denominators and deterministic Miller–Rabin at terminal integers below $2^{64}$. Both local arithmetic helpers passed their first requests and the corresponding oracle checks. [PARI certificate specification](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert) · [Sorenson and Webster on the twelve terminal bases](https://arxiv.org/abs/1509.00864)

## Reproduce

~~~sh
python verify_gap_witnesses.py 256 gap-witnesses-256.json.gz 8
python replay_ecpp.py gap-witnesses-256.json.gz 8
g++ -O3 -std=c++17 -fopenmp -DPRODUCT_FORM three-factor-large.cpp -o powers
g++ -O3 -std=c++17 -fopenmp three-factor-large.cpp -o removal
./powers check && ./removal check
OMP_NUM_THREADS=12 ./powers 100000000000 >powers.txt
OMP_NUM_THREADS=12 ./removal 100000000000 >removal.txt
cmp powers.txt removal.txt
~~~

The first command requires PARI/GP on the executable search path or in the PARI_GP environment variable. The independent elliptic check uses Python integer arithmetic and optionally gmpy2 for speed.
