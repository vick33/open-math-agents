# Binary shuffle squares of length 50

Exactly **482,495,813,266,766** binary words of length 50 can be split into two interleaved copies of the same word of length 25. This gives the half-length 25 term of A191755. Each source word is counted once across all its roots and interleavings. [Sequence definition](https://oeis.org/A191755) · [Earlier terms and algorithm](square-counts.md)

The inverse calculation constructs the compatible half-word languages for each residual queue and unions the possible pairs. It returned 12,132,477,084 half-word/queue memberships and the word count above. The forward calculation starts from the other side, building each word’s legal queues. Reversal and complementation reduce the joins to the ordered suffixes of its even-parity half-words. Its membership count also equals 12,132,477,084. The three disjoint forward ranges gave the following full word counts, including the complementary parity.

| Even half-word indices | Word count |
|---|---:|
| [0, 3,735,552) | 197,031,044,545,040 |
| [3,735,552, 5,308,416) | 65,315,240,012,392 |
| [5,308,416, 16,777,216) | 220,149,528,709,334 |

Run `python3 verify25.py` to validate contiguous coverage, reconcile the per-shard checkpoints, and compare the independent count. The first shard uses its completed checkpoint at 3,735,552. Its original job was stopped after this interval and its independently completed complement had both been preserved. [Forward implementation](shuffle-square-even.cpp) · [Inverse implementation](shuffle-square-folded25.cpp) · [Reconciliation](verify25.py)
