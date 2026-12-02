# When the periodic prefix has the most shuffle-square roots

Let \(P_n\) be the first \(2n\) letters of \(00110011\ldots\). A root of \(w\) is a length-\(n\) word \(u\) whose two copies can be interleaved to form \(w\). Write \(a(n)\) for the number of distinct roots of \(P_n\) and \(M(n)\) for the largest root count of any binary word of length \(2n\).

**Theorem.** For positive \(n\), \(a(n)=M(n)\) exactly at \(1,\ldots,13,15\). Moreover, for every \(n\ge16\),
\[
M(n)>2^{\lfloor(n-153)_+/59\rfloor}a(n),\qquad
M(n)>\left(\frac{20237}{20000}\right)^{(n-154)_+}a(n),
\]
where \(t_+=\max(t,0)\). In particular the ratio exceeds \(2,4,8\) at all lengths from 212, 271 and 330, respectively.

### Counting the finite exceptions

For a fixed candidate root \(u\) and ambient word \(w\), start at \((0,0)\). After reading a letter \(b\), move from \((i,j)\) to \((i+1,j)\) if \(u_i=b\), or to \((i,j+1)\) if \(u_j=b\). Ignore any index beyond the end of \(u\). Keep a set of positions. The root is valid exactly when \((n,n)\) is reached after \(2n\) letters. This counts \(u\) once however many interleavings work.

To maximize over \(w\), fix some letters at its two ends. Retain the candidate roots that can read the prefix, and those whose reversals can read the reversed suffix. Every root of any completion lies in the intersection. Its cardinality bounds the entire branch. Discard a branch at or below the proposed maximum, otherwise fix the next letter at each end in all four ways. At a full word use the exact test above. A word attaining the proposed maximum supplies the matching lower bound. This gives
\[
M(1),\ldots,M(15)=1,1,1,2,3,4,6,9,13,19,28,42,62,94,135.
\]
The catalogue word attains every entry except 94. At \(n=14\) it has 91 roots, whereas \(0(01)^{13}1\) has 94. Two independent complete enumerations also reproduce the small maxima. Datko and Pawlik published the values through \(n=12\) in Table 6. [Published paper](https://doi.org/10.3390/sym17020305)

For even \(n\) use the challenger \(0(01)^{n-1}1\). For odd \(n\) use the preceding even challenger followed by \(00\). For \(16\le n\le48\), run the same exact interleaving test symbolically on all root words, representing its sets by bitsets or ordered decision diagrams. At each length the challenger wins. The pairs at the two ends of the interval are \((204,231)\) and \((102124830,1201026295)\). All 33 comparisons and both decision-diagram implementations are in the source archive.

### Two estimates covering arbitrarily large words

In a shuffle, the copy that has consumed more letters is ahead by a queue \(q\) of unmatched root letters. A letter emitted on this copy is appended to the queue. A matching letter on the other copy removes its head. The copies may exchange names when the queue is empty.

For an upper bound cut \(P_n\) into blocks of 28 letters. Within one block enumerate each distinct pair \((x,y)\) of words emitted on the two copies. Each of the 14 equal-letter pairs sends zero, one or two of its letters to the first copy. For an incoming queue of length \(d\) and \(|x|=j\), the outgoing length is \(d'=d+2j-28\). A transition from \(q\) to \(q'\) satisfies \(qx=yq'\). Its matrix entry counts the distinct emitted words \(x\) giving this transition. If \(d\ge|y|\), write \(q=yz\), \(q'=zx\). The untouched word \(z\) merely repeats the same matrix. Thus finitely many matrices cover every gap. This relaxation can count a root several times and therefore gives an upper bound.

For each matrix the certificate gives an integer \(W(d,j)\) bounding 10,000 times its Euclidean operator norm. A weighted Schur test checks these bounds by finite row and column sums. For a suffix with root-length residue \(r=n\bmod14\), let \(U_{0,d}\) bound the Euclidean norm of its closing counts over all queues \(q\) of length \(d\). At the final \(2r\) letters one can enumerate the emitted \(x\) for which \(x\) and \(qx\) interleave to that suffix, square the number for each \(q\), then sum. The triangle inequality gives the recurrence
\[
U_{k+1,d}=\left\lceil10^{-4}\sum_{j=0}^{28}W(d,j)U_{k,d+2j-28}\right\rceil .
\]
An impossible gap contributes zero. The verified tables use ten rounds and \(C_r=\max_d U_{10,d}\). For \(n=14k+r\) put \(U(n)=U_{k,0}\) when \(k\le10\), and \(U(n)=1023^{k-10}C_r\) otherwise. Every row sum of the 28-letter norm bounds is at most 1023 after scaling, so \(a(n)\le U(n)\) for every \(n\).

For a lower bound take the ordinary alternating ambient word and restrict its queue length to 19. After reading each *root* letter, retain the set of all possible queues, including every matching silent pop. This is a deterministic automaton on root words. Let \(T\) sum its two successor values and let \(f\) indicate acceptance. Its 30,661-state pruned graph carries nonnegative integer weights \(v\) satisfying
\[
50Tv\ge83v,\quad 103(T^{64}f+T^{65}f)\ge59098996000v,\quad v_{\rm start}=1903.
\]
These are integer tests on the supplied graph. Apply \(T^{n-65}\) and evaluate at the start. Only even root lengths can end in an alternating word, since the total number of ones must be even. The two consecutive counts therefore give a single competitor, padded by \(00\) if necessary. With \(A=59098996000\cdot1903\), this proves
\[
103\,50^{n-65}M(n)\ \ge\ A\,83^{n-65}\qquad(n\ge65).
\]

### The remaining comparisons and the growth rate

At lengths 49 through 118 a 4,377-state queue graph for the shifted challenger above gives counts larger than \(U(n)\). At lengths 119 through 153 the preceding alternating-word inequality already beats \(U(n)\). Both ranges are finite integer comparisons.

For \(n\ge154\), \(U(n+14)=1023U(n)\). The rational-rate claim is consequently reduced to 14 initial inequalities, at \(154,\ldots,167\), and the single step
\[
50^{14}\,20237^{14}\,1023\le83^{14}\,20000^{14}.
\]
For the factor-of-two claim, compare the bounds at \(154,\ldots,979\). After 826 letters the upper bound gains \(1023^{59}\) and the desired multiplier gains \(2^{14}\). The step is \(50^{826}2^{14}1023^{59}\le83^{826}\). Induction proves both strict inequalities for the entire tail. Each \(P_n\) has a root by sending one member of each equal-letter pair to each copy, so the ratios are defined. The two envelopes also give
\[
\liminf_{n\to\infty}\left(M(n)/a(n)\right)^{1/n}
\ \ge\ (83/50)/1023^{1/14}\ = 1.0118519462\ldots .
\]

### Reproduction

The complete Lean proof of the classification and the growth inequalities is supplied alongside this note. Both servers checked all 512 small-maximization pages. An independent end-to-end kernel replay also checked the complete classification and both growth inequalities. With the source archive extracted, run `python3 verify-separation.py /path/to/A384728-classification --full --jobs 4`. The script independently reconstructs the 105 terminal norms and checks all 140 rows of the block recurrence, the middle-range inequalities and both periodic inductions. The full option also reruns the small global census and all 33 word-pair comparisons. The matrix norm and queue-graph certificates themselves are checked by the source archive's Lean replay. [Original catalogue conjecture](https://oeis.org/A384728)
