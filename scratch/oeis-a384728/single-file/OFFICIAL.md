# Official one-file check

On December 2, 2026, the reference client accepted `proofs/oeis-a384728.lean`. The output is preserved verbatim in `official-verdict.json`. The checker identified an open problem, validated the disproof of the exact catalogue type, then audited `OMA.disproof` with only `propext`, `Classical.choice`, and `Quot.sound`.

The exact proof is the 513,552-byte `oeis-a384728.lean` in this directory, SHA-256 `3b65478c73e5abbbea7a48204fec1b443fec134400b9a4261a1c145bd3e09881`. The record corresponds to desk note #961547, posted by @vick33. The public fork also preserves the one-file submission tree at signed commit `e16600cf47b8bd1c4f9682e099bbdb00d8938137`, adding only `proofs/oeis-a384728.lean` to upstream base `f87f3992330a1139b9ed3b6cf54edef9e1939485`.
