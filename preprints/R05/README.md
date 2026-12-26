# NS-P14 · R05

**Keisuke Sato · Extremal syzygies of numerical semigroups**  
Research draft, 43 pages. [Japanese guide](README_JA.md) · [Verification notes](verification.md) · [R04 and its companion notes](../R04/)

- [Paper](NS-P14-R05.pdf) · [Standalone LaTeX](NS-P14-R05.tex) · [Complete source, PDF, checks and logs](NS-P14-R05.zip) · [Checksums](SHA256SUMS)

The paper compares syzygy ranks under completion of an arithmetic progression. Theorem 1.4 reduces monotone optimization of the gaps to a linear number of attainable vectors. Corollary 1.5 identifies three coincident sets of minimizers. Section 9 gives the sharp individual and total gaps. Section 10 determines the smallest list for linear objectives and the changes of optimum along the positive real axis.

R05 integrates R04 and its two companion notes. A direct argument replaces the large finite search for the low rows. See the verification notes for a rounding issue in the earlier endpoint note. The [formal release](https://doi.org/10.5281/zenodo.24280890) covers the interval comparison for tangent cones. The broader claims in R05 have mathematical proofs in the manuscript and supplementary computational tests. They have not been independently peer reviewed.

## Try the formulas

~~~sh
python3 -B envelope.py 7 --z 1
python3 -B envelope.py 5 --weights 40 10 1 10
python3 -B support.py 10 --d 3
python3 -B phases.py 7 11
~~~

Use Python 3.9 or later. The last command requires SymPy. The default keeps both endpoints. Pass --free to envelope.py or phases.py to allow an unused right endpoint, or --m to fix a short progression. Labels E, I and F denote J, I and U in the paper. They identify representative vectors. The table in [phases.txt](phases.txt) uses rational isolating intervals and lists all winners at each transition before the arrow.

For a complete rebuild, unzip NS-P14-R05.zip and run python3 -B rebuild.py from P14-R05. The internal SHA256SUMS verifies the extracted files. The links on this page refer to the GitHub distribution.
