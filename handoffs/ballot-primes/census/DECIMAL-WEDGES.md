# Decimal prime counts in four wedges

For each decimal suffix read from the units digit, let D be the number of 1s minus the number of 2s and E the number of 3s minus the number of 4s. Count a prime if every suffix satisfies D ≥ 0 and |E| ≤ tD, where t is the indicated slope. Endpoint and boundary equalities are included. The prime 5 contributes to all four columns; 2 and 3 contribute to none.

| Endpoint | t=1/2 | t=1 | t=2 | t=√2 |
|---:|---:|---:|---:|---:|
| 10,000,000,000 | 42,348,138 | 93,020,238 | 108,392,271 | 93,048,955 |
| 100,000,000,000 | 329,058,714 | 775,434,511 | 921,617,329 | 775,888,167 |

All decade tables from 10 to 100 billion and their units-digit histograms agreed between Gaston and Beauty. There are 4,118,054,813 primes through the upper endpoint. The √2 comparison uses 2D² ≥ E² together with D ≥ 0. Gaston scanned low digits forward in an odd-only prime sieve. Beauty used a second prime sieve and removed digits from the high end. Both predicates also agree with explicit decimal-suffix reconstruction on 250,000 control inputs. Each result line gives the endpoint, the prime count, and four records containing a total and ten units-digit bins 0 through 9. The files have SHA-256 10241559c84f61b220492fa99b8b57370e418a8a738135739a316eac5e96ff96. [Driver](decimal-wedge.cpp) · [Gaston](wedge-30.log) · [Beauty](wedge-31.log)
