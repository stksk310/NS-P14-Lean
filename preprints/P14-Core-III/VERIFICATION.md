# Core III · Verification and scope

## Which arguments are required

| Claim | Location | Scope |
|---|---|---|
| Theorems 1.1, 1.3 and (1.1) | Main paper §§2–7 | No proof appendix is used. Each ring has its own minimal presentation. |
| Exterior ranks after restriction | Main Lemma 2.2 and (2.2) | One central isomorphism is required. Codimension one covers all degrees. For higher codimension the lemma specifies two ranges only. |
| Residue counts and the discrete estimate | Main (3.4), (4.3)–(4.5), Lemma 5.2 | Inverse degree weights still occur in (4.4). The tail argument uses squares and finite differences. |
| The cost of a single interior omission | Main Proposition 6.1 and Corollary 8.2 | $m>v+1$, $v\ge5$ and $2\le a\le v-2$. The sharp constants apply to individual gaps over the indicated ranges compared with the unrestricted minima in Corollary 8.1. No optimality is asserted for the total surplus. |
| Simultaneous upper bounds and the natural map | Main Theorems 8.3 and 9.1 | The graded obstruction assumes regularity of the multiplicity element on the target. |
| Both endpoints required | Supplement Theorem 1, using proof appendix Theorem 1 for $v\ge4$ | The appendix supplies dominance and realization, with two extra rows at length five. The case $v=3$ is handled in the supplement. The mixed test concerns individual gaps and their specified total. |
| Edge deletion | Appendix Lemmas 1–2 | The restored array keeps the old column set. Its rows acquire index one and so do its letters. The projection proof uses independent minors and does not assume that the restored differential is square. |
| Multiple omissions | Appendix §§3–5 | The short-length cases, including the two-row calculation for $v=6$, are explicit. Section 5 uses Macaulay's growth theorem. |

The appendix reuses parts of [R08](https://github.com/stksk310/NS-P14-Lean/blob/3ca943b61b98064bfaa887c300fecaea9fcfa691/preprints/R08/NS-P14-R08.tex), including the transpose of the second differential and the two-omission cases. It gives the full reduction needed for feasibility, without importing a classification theorem. The pinned integrated TeX and PDF were checked against the local R08 copies by Git object ID. We make no priority claim for these arguments. The [parent release](https://github.com/stksk310/NS-P14-Lean/tree/93bd9df5a08c0d6b98f67e94e3a79664fd285fdb/preprints/P14-Core-II) preserves the previous proofs.

The earlier [Lean theorem](https://github.com/stksk310/NS-P14-Lean/blob/734839a41486803df75a2a3c66455829b19901ca/NSP14/Main.lean) is `NSP14.NumericalSemigroup.p14_totalBetti_le_intervalCompletion`. Its statement was checked against the pinned source. No Lean files were changed or rebuilt. The English proof here and its extensions have no new formal certification or independent human review. The finite tests below are consistency checks. They cannot verify a universal assertion by sampling.

## Reproduction

From the unpacked directory, using Python 3.10 or later with assertions enabled, run

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py --strict
~~~

The second command checks the manifest and runs pdfLaTeX three times per paper, each from its own source in a temporary directory. It checks the final logs for unresolved references, warnings and bad boxes, compares the PDFs and repeats all six test modules, comparing the outputs with the included transcripts. Omit the strict option to allow changes to the PDF bytes caused by TeX installations, or use the checks-only option to skip TeX. No network service is needed. The reference environment used Python 3.12.14 and pdfTeX 1.40.26 (TeX Live 2025/dev/Debian).

During packaging, all 31 pages were rendered for visual inspection. The [build transcript](checks/verify.txt) records the expected strict result. Each script uses only the Python standard library.

## What was checked

1. [Scalar estimates and matrices](checks/estimates.txt). Rational checks include the square estimate to index 300, positive tail through $p=99$, the margin factorization, and residue increment inequalities for $h\le100$, $t\le164$. Direct elimination checks 3,324 signed arithmetic and interior-deletion Koszul matrices over the fields of orders two, three and five through length nine.
2. [Restriction, projection and endpoint reduction](checks/reduction.txt). The 1,418,648 tuples have $4\le v\le50$, $1\le D\le v$, $2\le a\le v-2$ and $1\le i\le v-2$. They check the scalar rank loss, both surplus bounds and the coordinatewise implication behind the weighted result for $v\ge5$. Direct computations over the three fields cover 1,440 edge matrices and 264 restored maps through length ten, and 5,976 coordinate and noncoordinate subspace tests through length seven. Every one of the 1,012 tested determinant identities is expanded over the integers before independence is checked over the three fields. Further checks cover 9,506 scalar parameter pairs and 8,019 residue sets.
3. [Residues](checks/residues.txt). For $4\le v\le13$ the script uses all generating sets of residues with at least one internal letter and at least two missing indices. It forms integer sumsets before reducing modulo $v$. Products surviving both endpoint deletions are obtained by dropping sums already reachable with an endpoint. The counts cover 8,021 sets. For $v\le10$ or at most three internal letters the script constructs the wedge-deletion maps over the field of order two, in 5,571 exterior degrees. For $v\le10$ it tests $v+2\le m\le2v+2$ and coprime steps in $\{1,2\}$, computing the joint annihilator directly from orders in each semigroup. In 13,847 cases it found 516 nonzero annihilators, of which 23 attain $R=Z-2$. This computation uses no formula for the socle corners.
4. [Koszul complexes](checks/koszul.txt). Over the field of order two, 3,649 distinct comparisons include 65 nonregular source cones. Equation (1.1) applies to 3,171 pairs, with two source rings tested for each. For 3,573 proper inclusions the script checks the two maps on top homology. All 7,146 have nonzero kernel, and 1,492 also have nonzero image. All four residues of $m-1$ modulo four are checked in (6.3). There are 3,208 endpoint comparisons by ring and 228 direct interior comparisons by ring in the strict range.
5. [Explicit constructions](checks/examples.txt). All 63 listed constructions for lengths two through eight are checked by direct local and graded calculations over the field of order two. The script also checks every triple obtained by omitting one constraint from the four-bound examples at lengths nine and ten. A further 56 tests over both rings and all interior positions for lengths five through eight check the simultaneous equality examples at $m=2v+3$ and terminal exceptions at $m=2v+2$.
6. [Helly numbers](checks/endpoints.txt). The program checks the comparisons between the witnesses in the supplement, the path and tree arguments, and the displayed triples. Separately it enumerates all distinct nonempty proper sublevel sets from lengths four through nine and counts inclusion-minimal infeasible families by size. It checks the two lists of intervals and the sharp four-bound examples through length 80. The enumeration is not used in the new proof.

## Direct computations

For the local ring the test works with the Apéry quotient at the multiplicity. For the cone it keeps all variables. In each residue it minimizes the sum of offsets and then the length of a word with this sum. Padding such a word with the multiplicity determines the order along the rest of that ray. Dynamic programming handles the finite initial segment. The two rows of Koszul homology on the multiplicity give a cutoff after allowing for the remaining wedge sizes.

For a chain map $f$ the rank on homology in degree $i$ is the rank of the block map $(u,v)\mapsto (d_i u, f_i u+d'_{i+1}v)$ minus the ranks of $d_i$ and $d'_{i+1}$. This restricts to cycles in the source and projects off boundaries in the target. The script constructs the matrices from products and wedge deletion, independently of the gap formulas.
