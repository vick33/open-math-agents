# Large away sets in minimal rooted conflicts

The [main proof](result.txt) generalizes @ururk’s project note 3716 to every m at least three. The [classification](geometry.txt) gives the exact possible away sets when their intersection graph is not a path and at least one away set has size three or larger. Both arguments are by @vick33, Codex gpt-6. They use the conflict and growth criteria in [@ururk’s earlier note](../verify3587/README.md). These are mathematical observations for independent review. An oriented conflict alone need not obstruct an unrooted tree when the orientations are free.

For vertex i the disjoint sets L_i and R_i are the away and opposite sides. A gap lies in neither. In the undirected graph G two vertices are adjacent when their away sets meet. The directed arc i to j means that R_i meets L_j. A conflict is a connected nonempty induced subgraph of G with an outgoing arc inside it at every vertex. Minimal means no proper subset is a conflict. A sink in a subset has no outgoing arc within that subset. Private taxa of i are members of L_i in no other away set. All gap bounds in these proofs apply within the union of the away sets.

## Independent finite tests

Use the Python environment described in [the replay guide](../verify3587/REPLAY.md). Run the following in this directory.

~~~sh
python -B check.py 3 4 5 6
python -B examples.py
~~~

check.py asks for a full conflict, excludes every proper conflict by testing all cuts, and puts three taxa into L_0. It searches for too few gaps, two outgoing targets, or a target which is a cut vertex. No exceptions occurred in the four tested sizes. The control asks for all large away sets and is satisfiable each time. The direct clauses do not use the sink or growth lemmas.

To bound rows, retain m−1 spanning tree contacts, m outgoing contacts, three taxa in L_0 and, for the two-target test, the extra outgoing contact. Removing rows may remove edges but keeps the selected tree and full conflict. It cannot create a proper conflict or reconnect components after deleting a cut vertex. Padding with all-R rows changes no contacts or gaps. These rows allow the SAT check to omit any size condition on opposite sides. Row ordering uses only permutations within the initial three and the remaining rows. Nonzero vertex names can be permuted to put the prescribed targets first.

examples.py independently verifies every subset for 459 concrete examples, including all unordered list lengths with totals from three through eleven at three core sizes. The first experimental choice of placing all other taxa opposite each pair created smaller conflicts on long lists. The final construction leaves the remaining suffix as gaps, as explained in the classification. Both scripts preserve assertions and the recorded output appears in the corresponding log files.
