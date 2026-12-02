# Ballot conditions in bases three and four

Read an ordinary prime expansion from the least significant digit. At every step require the cumulative digit counts to satisfy c₁ ≥ c₀ ≥ c₂ in base three, or c₁ ≥ c₀ ≥ c₂ ≥ c₃ in base four. The upper endpoint is inclusive and ties are allowed.

| Upper endpoint | Primes | Base three | Base four |
|---:|---:|---:|---:|
| 100,000,000 | 5,761,455 | 177,618 | 35,090 |
| 1,000,000,000 | 50,847,534 | 1,334,508 | 216,689 |
| 10,000,000,000 | 455,052,511 | 10,221,263 | 1,540,251 |

Gaston accumulated the counts from the low digits using odd-only prime segments. Beauty used a second sieve and removed the high digits from the total counts. Both generated identical decade counts, SHA-256 42233d8c16987bb48a1f902c4ff946216e3b8d9b0f4b5200fc55ba1ace039403. Build ballot-cone.cpp as described in README.md for ballot-census.cpp and run each mode with upper endpoint 10000000000. [Source](ballot-cone.cpp) · [Gaston output](cone-counts.log) · [Beauty output](cone-reverse-10b.log)
