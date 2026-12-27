# R08 verification record

## Scope

The baseline is [R07 at 156e3f7d](https://github.com/stksk310/NS-P14-Lean/tree/156e3f7d2e4a645e015fe91bacb4f80877aee935/preprints/R07). The starting [two-omission note](https://github.com/stksk310/NS-P14-Lean/tree/0953a981bab545c5447ff2f3e48bbf8e674a4dd8/preprints/R08) predates the three- and four-omission theorems. Its last open question is addressed in R08. All six input digests in inputs.sha256 were checked. The original Lean interval result is unchanged. There is no new Lean build. The mathematical extensions and finite certificates were developed and checked with AI assistance. Priority and independent human review remain open.

## Proof map and checks

Numbers in this section refer to the full edition.

| Result | Key dependence or boundary |
|---|---|
| Section 6 | At two omissions use the product estimate in Sections 19 and 20, which do not invoke Section 6. The parameter r counts the surplus pair sums. At h ≥ 8, (r−j)₊(j+1) ≤ h−j. At h = 4 through 7 the cutoff rank supplies the shortfall. The exceptional reflected cutoff is treated before using regularity. The older independent argument is preserved for Core in paper/elementary.tex. |
| Theorems 18.1 and 18.2 | The ceiling correction must include the transient hole and its reflection. At L = 7 a second two-omission configuration attains the maximum. For L = 3 through 6 the normalized lists with nontrivial gcd also enter the calculation. The boundary m = L+1 loses at the top rank for full pair sums. |
| Theorem 18.3 | The star test uses a pencil and a separate specialization of a rank test. For the exceptional lists seven products, the two-dimensional residual pairing and the jet lower bound determine the low range. Limiting the gain to i ≤ h−8 is essential. At i = h−7 the same jet value is below the block. The vanishing at i = h−2 rules out simultaneous equality. |
| Lemma 22.2 | Only the free form's coefficient windows enter the matrices. Capping all distances at 3t+2 keeps disjoint windows disjoint. Extending either end is justified by multiplying by a monomial. The classification excludes the contiguous and periodic winners and uses a smaller test only for the two exceptional lists and their reflections. The matrices have at most ten rows and fifteen columns. |
| Corollary 23.1 | The mixed Betti entry requires adding ranks from opposite sides of the change of sign. The exceptional increment there first becomes positive at L = 26. Separate coordinate maxima cannot just be added. |
| Theorem 23.2 | For distance six from the top, the quadratic relation space on the residual sextics has dimension at most one by a unit minor. It is independent of the two remaining points. A relation forced by the missing direction would vanish at a general ordered pair. This gives the extra binomial term. At h = 18 the gain 39203 is below the loss lower bound 42841. At h = 19 the gain 89846 exceeds the loss upper bound 87840. |
| Theorem 18.4 and Section 24 | A triple supported on an extreme digit set cannot acquire a middle letter by replacing a pair. For the exact one-ended count the boundary L = 2q−1 uses the bridge triple with first entry 1. The two-ended construction gives a lower bound for all t ≥ 5 at L ≥ 3t+2. It makes no universal assertion at L = 3t+1. |
| Section 25 | The ordered point estimate uses geometric integrality and the stated Cohen–Macaulay hypotheses. Repetition of rows multiplies differences of cubic counts by the number of degree-three row multisets. In the gluing construction the primitive common vector gives a domain, and the first and last differing coefficients retain their signs on multiplication. |
| Section 26 | This part drops full pair sums. Its earlier result on three omissions concerns the tangent cone. The two-omission example with characteristic dependence is compatible with characteristic-independent maxima. |

## Computational proof obligations

Run in checks using Python with assertions enabled. Only the standard library is needed for the three new proof scripts. A fixed search sequence selects candidate witnesses. Acceptance depends on exact calculations. Run the following commands individually.

~~~sh
python3 -B small.py
python3 -B windows.py
python3 -B short_dense.py
~~~

* The four short two-omission lengths use 6, 28, 84 and 170 tables. The integer differential elimination has only unit pivots.
* Three omissions use 71 pencil, 71 product and 71 triple tests. Four omissions use 1508 pencil, 1505 eight-product, 3 seven-product and 1508 triple tests. The search uses 1037 and 22824 integer specializations. The code checks exact divisions and integral kernel vectors. A successful integer specialization certifies all primes outside its determinant factors. A separate extension-field witness can discharge 2 or 3. Every final gcd must be one. These counts concern the generic residual maps after finite reduction.
* For shorter lists with full pair sums there are 1, 4, 2, 12 and 32 reflection classes in the five nonempty rows. The 432 differentials have summed rank 73355. Unit pivots certify all characteristics.

The earlier integer tables in Section 26 and their original logs are retained. To reproduce those tables use python3 -B units.py with argument lists 9,3 6,3 7,3 8,3 5,2 6,2 7,2 8,2 9,2 and 10,2 10,3 in two runs. See [the R07 source bundle](https://github.com/stksk310/NS-P14-Lean/blob/156e3f7d2e4a645e015fe91bacb4f80877aee935/preprints/R07/NS-P14-R07.zip) for its verification history. These large earlier tables were not recomputed for R08.

## Additional checks repeated for R08

The following scripts, in addition to the three proof scripts, ran with Python 3.12.14 using python3 -B and no arguments. Outputs matched the same-stem transcripts byte for byte.

| Files | Scope |
|---|---|
| checks.py | Four signed quintic determinants, and the residual choices on 19580 two-omission lists through L = 50 |
| numerical.py, extensions.py | Direct numerical exponent matrices in characteristic two and sample complete-pair-sum layers, including 1752 pairs of local and cone tables in numerical.py |
| products.py | Unit minors of the two jet pairings, integral first and second entries at lengths 13 through 15, both ends for t = 5 through 43 at three lengths each and ternary digits through d = 4 |
| exchange.py | The two 8 by 8 minors for the second point, the small correction table of Section 6, arithmetic and signs through h = 160 and direct characteristic-two differences for L = 15 through 18 |
| profiles_test.py, ranks.py, block_test.py, torsion_test.py, scroll_test.py, higher_test.py, extremal_test.py | Earlier tests of comparison, blocks, characteristic changes, projections and the extremal constructions |

Examples in selected fields are cross-checks. The general claims use the proofs and explicit finite certificates in the manuscript. Other inherited transcripts remain historical.

## Files and builds

The full paper was built three times from each of modular and standalone TeX in separate clean directories. The final PDF bytes match. The build script rejects unresolved references, box diagnostics and warnings. The editions script prepares all three shorter editions from the same sources. The layout script checks unique labels, references, bibliography usage, PDF text boxes and internal destinations, and renders every page. See build.txt, editions.txt, layout.txt and PDF.sha256. The source archive contains the short Omissions PDF and all standalone and modular TeX sources. The full, Core and Geometry PDFs are separate downloads.
