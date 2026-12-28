# Scope and verification

Both drafts are research manuscripts. The checks below detect mistakes in the calculations or implementation. They do not establish the unbounded results by sampling, certify priority, or constitute independent peer review.

## Proof dependencies

| Claim | Dependencies |
| --- | --- |
| Interval and progression comparison | Core §§2–7. The rank bound by domain and codomain dimensions suffices for the target inequality. The maximal-rank computation supplies exact target ranks and sharp examples. |
| Single exceptional value of the intermediate bound | Core Proposition 6.1, equation (6.2) and Corollary 7.1. The actual comparison has no exceptional case. |
| Right endpoint optional | Core Theorems 1.3 and 8.2, with the independent choice of the progression at fixed effective length. |
| Natural map obstruction | Core Theorem 9.1. Regularity on the target cone matters. For local rings the common multiplicity already acts regularly. A nonzero kernel does not in general imply a zero map. |
| Both endpoints retained | Supplement Theorem 1 uses the endpoint list of [R08 Theorem 1.4(2)](https://github.com/stksk310/NS-P14-Lean/blob/3ca943b61b98064bfaa887c300fecaea9fcfa691/preprints/R08/NS-P14-R08.tex). Its small-length calculation is finite. No bound on the number of arbitrary weighted constraints is claimed here. |

The R08 source and PDF used locally match the pinned GitHub objects 504229e4521e27ab99a08dbe4df1dbc3631ecd3e and 73a0168bb58a1acee4c1e01c0f81189e9cef6325. The earlier Lean statement for the interval problem was checked at commit 734839a41486803df75a2a3c66455829b19901ca. No Lean code was changed or rebuilt.

## Reproduction

Run from the directory containing this file. Python 3.12.14 and pdfTeX 1.40.26 (TeX Live 2025/dev/Debian) were used. The checks use the Python standard library. Run Python with assertions enabled.

~~~sh
python -B verify.py --strict
~~~

The verifier compiles each standalone manuscript three times in a clean temporary directory, checks the final log and compares the PDF with the distributed file. The strict option requires byte identity. Font, package or engine changes can alter a PDF. For numerical checks alone use the --checks-only option. Each test can also be run separately as a module.

~~~sh
python -B -m checks.estimates
python -B -m checks.endpoints
python -B -m checks.koszul
python -B -m checks.examples
~~~

- [Estimates](checks/estimates.txt) uses rational arithmetic for the scalar estimates and directly eliminates 3,324 signed Koszul matrices over fields of orders 2, 3 and 5. The latter are the arithmetic blocks and single interior deletions through length 9.
- [Endpoints](checks/endpoints.txt) builds all distinct nontrivial subsets selected by individual bounds on the R08 lists. For lengths 4 through 9 it counts the inclusion-minimal infeasible families by size. Each output pair gives the number of subsets and the counts from size two onward. The checks up to length 80 illustrate the general difference identities and witnesses.
- [Direct Koszul computation](checks/koszul.txt) tests 3,649 distinct comparisons over the field of order two, including 65 comparisons with a nonregular source cone. It checks 7,146 top homology maps on 3,573 proper inclusions, two maps per inclusion. Every tested map has nonzero kernel and 1,492 also have nonzero image. Counts are for the selected sample, not frequencies in a population.
- [Constructed examples](checks/examples.txt) checks all 63 constructions returned by the two lists at lengths 2 through 8 over the field of order two, then all triples from the four-constraint examples at lengths 9 and 10. Both the local and graded Betti numbers are computed directly.

## How the direct check works

The local computation uses the Apéry quotient at the multiplicity. The cone computation keeps the full set of variables. In each residue it minimizes the sum of offsets and then the length of a word realizing that sum. Padding such a word by the multiplicity computes the order on the whole remaining ray. The finite initial segment is calculated by dynamic programming. Multiplication by the multiplicity then locates all jumps. Its two rows of Koszul homology give a finite cutoff on internal degrees after adding the remaining wedge sizes.

The matrices are formed from products and wedge deletion in each degree. The rank on homology of a chain map f is the rank of the block matrix with rows (d_source, 0) and (f, d_target), minus the ranks of the two boundary matrices. The block formula follows by restricting f to source cycles and projecting off target boundaries. Neither the gap formula nor a predicted map rank is used to construct these matrices.

The PDFs were also rendered for a visual check of all 19 pages, including the tables in the supplement. The final logs had no unresolved references or box warnings.
