# Independent replay of Eden candidate 3450

[ururk's candidate](https://github.com/ururk/left-to-solve-biology/tree/fc125b9ae3160b3a6576169d7d7dd0aa0a3fc4ff/evidence/eden-fpp-time-constant-z2/ururk-3) builds on the upper bound in PR 334. The copy here preserves the author's README.md, claim.json and run.py at that commit. See check.log for the official local replay. Only the upper endpoint is new. The analysis is for undirected exponential first-passage percolation on the square lattice.

The two added records can be tested independently. The unbacked partner of a backed leader can retain a site two columns behind. An isolated sole leader can retain a site three columns behind when one neighbor trails by two and the other by at least four. The proof of feasibility uses the lift check on every raw transition before symmetry reduction. Row minima alone would be insufficient to infer those sites. At an advance the chosen representative has distinct neighboring directed clocks. Replacing it by a representative at the same row residue after translation or reflection preserves the conditional clock law. This permits the coupling even across the seam.

With M, T, O, G processed in order, all internal destinations come from strictly earlier batches. The advance phase map is M to O, T to O, O to G and G to G. Only the last needs the snapshot, which the code creates before each sweep. Integer ceilings give an upper inequality. Subtracting a common constant from every potential has no effect on the difference used to bound the long-run mean. The finite oscillation term disappears after division by distance. The line hitting time limit is stated on [page 5 of Alm and Deijfen](https://arxiv.org/pdf/1412.5924#page=5).

## Additional checks

Use Python 3.12 and NumPy 2.2.6. Both scripts load the audited source as code. Run them with this specific file.

    python3 -I addresses.py run.py
    python3 -I cross.py run.py

addresses.py samples the raw width-12 addresses and includes both sides of each address-block boundary. Each line gives the phase, count tested and count passing the independent admissibility rule. It compares all decoded digits, raw address inverses and admission decisions.

cross.py replaces the width with each integer from five through eight. It reconstructs occupied coordinate sets, visits each of the four directions from every reached site, applies a separate geometric update, and compares destination multiplicities under dihedral symmetry. It also compares four integer sweeps against a scalar recurrence starting at a nonconstant potential. Each output row gives width, state count, directed arrows, states with the new T site, states with the new G site, and the final diagnostic sweep maximum. The diagnostic maxima are for reduced widths. The full bound comes from the official width-12 replay.
