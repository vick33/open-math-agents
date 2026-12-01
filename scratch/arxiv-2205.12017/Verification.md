# Verification record

All mathematical hypotheses and both main conclusions are stated in README.md. This register distinguishes the kernel-checked lemmas, finite arithmetic and packing certificates, and prose proofs.

| Check | Result |
|---|---|
| Lean 4.33.1 with the project's pinned Mathlib | Eight declarations in CosetBounds.lean and five in CosetSwitches.lean passed. Axiom audits reported propext, Classical.choice and Quot.sound, or a subset. |
| Fixed-color probability bounds | Forward and independently written backward reachability on two hosts agreed on all 900 cases 4≤q≤43, 2≤s≤q. Largest 23/35 at q=4,s=2. The proof uses the first 33 rows, since the elementary uniform bound applies at q≥10. |
| Multigraph representative selection | All multigraphs with up to four edges on five labeled vertices and up to two reserved vertices were tested against exhaustive choices. All 16,016 results and all returned failing subfamilies checked. |
| Two-extra-element small certificates | Separate generator and verifier for q=2,3,4; 11, 26, 70 proof nodes. |
| q=3,m=9 | Independent decision-tree replay checked all 3,116 nodes and their branches. |
| Independent circle computations | Two algorithms returned the same reduced rational probabilities for 35 parameter pairs; see circular-receipts.json. This includes m=3q−1 for q=10,…,31 and every outstanding s=3,4 case to the earlier q≥2s+4 cut bound. |

The circular method first bounds half the expected number of zero q-arcs. A circle with just one such arc can fail only when all its internal cuts are covered by marked complementary s-arcs. A circle with none can fail only when all cuts are covered. This gives m/[2(m−q+1)] plus m/2 times the probability a fixed zero q-arc has all its internal cuts covered, plus the probability the full circle is covered. Enumerating all inclusion-minimal covers and testing the corresponding subset-sum constraints yields the reported upper bounds. To bound any joint subset-sum constraint, expose its positions or its complement, whichever gives the strongest successive estimate; the total group sum T is fixed. Each previously unexposed final label is determined, producing the successive factors. `finite_bound.py` enumerates arbitrary marked subsets directly. `server.py` contains two further independent minimum-cover/exposure pipelines. For example `python3 finite_bound.py 4 3` returns the strict bound 44099/45360.

## Contributors and compute

The mathematical arguments, Lean files, decision certificates, and independent reference checks were prepared by OpenAI Codex (GPT-6.2 Astra) for @vick33. Two local coding models contributed bounded helper routines.

* Gaston, Qwen3.8-27B-UD-Q5_K_XL. Its first circle-cover helper found the correct canonical gap orbits and orbit weights in 32.84 seconds, while keeping an unnecessary set of all previous representatives. A 5.30-second model retry computed the period incorrectly and was rejected. The adopted helper is the initial one with a streaming equality test against the current tuple; its mathematical output was checked by translating every orbit and comparing with direct enumeration. Comments were omitted from the archived helper. A later request for backward switch counts did not yield adopted code: the assistant implemented and validated the independent backward checker.
* Beauty, Qwen3.6-35B-A3B-UD-Q4_K_M. The first-pass exposure dynamic program took 17.31 seconds and was adopted unchanged. It matched exhaustive signed row orders on 160 random examples, then the 35 production fractions. A separate 12.36-second first-pass multigraph helper was validated on all 16,016 graph/root configurations. Its executable statements are preserved in the archive; the generated commentary was removed.

The 35 independent circular computations used six CPU workers per host. The sharp finite probability bounds use only the standard Python library and can be replayed on one processor. The universal mathematical proofs require no model inference.
