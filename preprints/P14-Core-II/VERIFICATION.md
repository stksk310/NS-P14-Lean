# Core II · Verification and scope

## Which results use which proof

| Claim | Argument in this release | Limits |
|---|---|---|
| Theorem 1.1 and (1.1) | §§2–7 of the main paper | The original interval inequality is also formalized separately. The new proof and the rank estimates have not been ported to Lean. |
| Width bound, strict comparison, equality | Corollary 1.2 and §7 | Positive degrees refer to the ranges specified in the statements. Each ring uses its own minimal presentation. |
| Defect of the two-endpoint reduction | Lemma 5.2 | The hypotheses of §5 include normalized indices, at least two omissions for the lemma, and $m>v+1$. The example with generators $9,10,14,15,16$ shows sharpness for positive socle dimension. |
| Single deletion | Proposition 6.1, (6.2), Corollary 7.1 | The hyperplane argument from R08 concerns an interior deletion. The two edge deletions use separate products. The exceptional first rank concerns an intermediate bound. |
| Minimal gaps and simultaneous bounds with right endpoint optional | Theorems 1.3 and 8.2 | The field, choice of ring and effective length are fixed. The progression may vary. |
| Obstruction on top Koszul homology | Theorem 9.1 | In the graded case the multiplicity element must be regular on the target. A kernel may coexist with nonzero image. |
| Simultaneous bounds with both endpoints required | Supplement, Theorem 1 | The supplement uses [R08, Theorem 1.4(2)](https://github.com/stksk310/NS-P14-Lean/blob/3ca943b61b98064bfaa887c300fecaea9fcfa691/preprints/R08/NS-P14-R08.tex) for the list when $v\ge4$. The new short-length proof uses the formulas for that list. Its earlier classification is not reproved here. |

The earlier [Lean theorem](https://github.com/stksk310/NS-P14-Lean/blob/734839a41486803df75a2a3c66455829b19901ca/NSP14/Main.lean) is `NSP14.NumericalSemigroup.p14_totalBetti_le_intervalCompletion`. Its statement was checked against the pinned source. No Lean files were changed or rebuilt. The English proof here and its extensions have no new formal certification or independent human review. The finite tests below are consistency checks. They cannot verify a universal assertion by sampling.

## Reproduction

From the unpacked directory, using Python 3.10 or later with assertions enabled, run

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py --strict
~~~

The second command checks the manifest and runs pdfLaTeX three times per paper, each from its own source in a temporary directory. It checks the final logs for unresolved references, warnings and bad boxes, compares the PDFs and repeats all five test modules, comparing the outputs with the included transcripts. Omit the strict option to allow changes to the PDF bytes caused by TeX installations, or use the checks-only option to skip TeX. No network service is needed. The reference environment used Python 3.12.14 and pdfTeX 1.40.26 (TeX Live 2025/dev/Debian).

During packaging, all 20 pages were rendered for visual inspection. The [build transcript](checks/verify.txt) records the expected strict result. Each script uses only the Python standard library. The source PDFs and TeX files of the prior Core release are preserved in the [parent archive](https://github.com/stksk310/NS-P14-Lean/tree/836565262b8c4610a989f00aa5956b7eba3026e2/preprints/P14-Core).

## What was checked

1. [Scalar estimates and matrices](checks/estimates.txt). Rational checks of the multiplicity estimate, the factorization of its margin and the increment inequalities. The endpoint check varies the number of internal letters up to 100 and the number of omissions up to 164. Direct elimination checks 3,324 signed arithmetic and interior-deletion Koszul matrices over fields of orders two, three and five, through length nine.
2. [Residues](checks/residues.txt). For $4\le v\le13$ the script uses all generating sets of residues with at least one internal letter and at least two missing indices. It forms integer sumsets before reducing modulo $v$. Products surviving both endpoint deletions are obtained by dropping sums already reachable with an endpoint. The counts cover 8,021 sets. For $v\le10$ or at most three internal letters the script constructs the wedge-deletion maps over the field of order two, in 5,571 exterior degrees. For $v\le10$ it tests $v+2\le m\le2v+2$ and coprime steps in $\{1,2\}$, computing the joint annihilator directly from orders in each semigroup. In 13,847 cases it found 516 nonzero annihilators, of which 23 attain $R=Z-2$. This computation uses no formula for the socle corners.
3. [Koszul complexes](checks/koszul.txt). Over the field of order two, 3,649 distinct comparisons include 65 nonregular source cones. Equation (1.1) applies to 3,171 pairs, with two source rings tested for each. For 3,573 proper inclusions the script checks the two maps on top homology. All 7,146 have nonzero kernel, and 1,492 also have nonzero image. All four residues of $m-1$ modulo four are checked in (6.2).
4. [Explicit constructions](checks/examples.txt). All 63 listed constructions for lengths two through eight are checked by direct local and graded calculations over the field of order two. The script also checks every triple obtained by omitting one constraint from the four-bound examples at lengths nine and ten.
5. [Helly numbers](checks/endpoints.txt). The program checks the comparisons between the witnesses in the supplement, the path and tree arguments, and the displayed triples. Separately it enumerates all distinct nonempty proper sublevel sets from lengths four through nine and counts inclusion-minimal infeasible families by size. It checks the two lists of intervals and the sharp four-bound examples through length 80. The enumeration is not used in the new proof.

## Direct computations

For the local ring the test works with the Apéry quotient at the multiplicity. For the cone it keeps all variables. In each residue it minimizes the sum of offsets and then the length of a word with this sum. Padding such a word with the multiplicity determines the order along the rest of that ray. Dynamic programming handles the finite initial segment. The two rows of Koszul homology on the multiplicity give a cutoff after allowing for the remaining wedge sizes.

For a chain map $f$ the rank on homology in degree $i$ is the rank of the block map $(u,v)\mapsto (d_i u, f_i u+d'_{i+1}v)$ minus the ranks of $d_i$ and $d'_{i+1}$. This restricts to cycles in the source and projects off boundaries in the target. The script constructs the matrices from products and wedge deletion, independently of the gap formulas.
