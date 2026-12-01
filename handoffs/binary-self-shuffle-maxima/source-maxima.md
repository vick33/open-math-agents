# Maximum number of distinct self-shuffles of a binary word

For n=18 through 25, the maxima are 12,649,256; 35,571,154; 108,698,684; 326,104,802; 1,018,742,576; 3,188,200,086; 10,717,393,464; and 32,146,723,199. Two exhaustive algorithms agree on every maximum, every tie count, one maximizing word and the total incidence count over all roots. The entry and the published table we checked previously ended at length 17. [OEIS A331850](https://oeis.org/A331850) · [Datko and Pawlik, Table 2](https://doi.org/10.3390/sym17020305).

| Root length | Maximum distinct self-shuffles | One maximizing root |
| ---: | ---: | --- |
| 18 | 12,649,256 | 011100000111110001 |
| 19 | 35,571,154 | 0111000001111100001 |
| 20 | 108,698,684 | 01110000011111100001 |
| 21 | 326,104,802 | 001111000000111110001 |
| 22 | 1,018,742,576 | 0111100000011111100001 |
| 23 | 3,188,200,086 | 01110000011111000001110 |
| 24 | 10,717,393,464 | 011100000111111000001110 |
| 25 | 32,146,723,199 | 0111000001111110000001110 |

## Counting arguments

Fix a binary root u. In a shuffle prefix of length t, let the state be the set of i for which one copy of u has supplied i letters and the other has supplied t−i. On appending a bit b, try each copy that can read this bit next. A set of indices is a deterministic state for the emitted prefix. Two distinct emitted bits create two distinct words, including when both bits happen to give the same destination set. A dynamic program counts distinct emitted words by their length and destination state. The first implementation runs this computation independently for every root starting in zero. Complementation accounts for roots starting in one. Each root count was also checked by explicit positional schedules for n≤8.

The second algorithm builds a directed acyclic graph representing finite languages of suffixes. At a grid cell (i,j), the two possible copies emit one of the symbols u[i] and u[j]. Children reached under unequal symbols represent disjoint sets of emitted words. If the symbols agree, their children must be joined by an exact set union. Split each language node by first bit and apply union recursively to each child; intern nodes with identical ordered children. The two terminal nodes distinguish the empty language and the singleton empty word. The count at the root of this graph equals the number of distinct self-shuffles. Swapping the two copies makes the grid symmetric, and reversal and complementation preserve the counts. The program restores orbit multiplicities when collecting tie counts and total incidences.

The methods differ in both state representation and how they avoid counting duplicate words. Counts for one source fit in 64 bits since they are at most the number of positional shuffles, at most binom(50,25) here. Each observed incidence sum is bounded by the verified maximum times the number of roots with initial bit zero, also below 2^64. The displayed maximizing roots use the usual left-to-right convention. The integer roots in the logs encode the first character in their least significant bit.

## Reproduction

The commands below generate a fresh check for an individual length. The programs accept every length from 1 to 25. Compiling with assertions enabled preserves the independent small-input direct oracle.

~~~sh
g++ -O3 -march=native -std=c++17 -fopenmp shuffle-max25.cpp -o source-dp
g++ -O3 -march=native -std=c++17 -fopenmp shuffle-source-dag25.cpp -o source-dag
OMP_NUM_THREADS=16 ./source-dp 25
OMP_NUM_THREADS=16 ./source-dag 25
python3 verify-source-maxima.py .
~~~

The receipt checker compares the two archived sets of independent runs, checks the earlier values at lengths 13 through 17 and regenerates `source-maxima.tsv`. Diagnostics and hashes were inspected on the coordinator. Gaston’s source-count routine needed its table bounds corrected before use. The language-union implementation was written independently.
