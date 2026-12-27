# R06 verification record

## Scope

The base is the R05 manuscript distributed in stksk310/NS-P14-Lean at 672b778695748608908f4a66b937085b215fd040. The local R05 file digests are in audit/inputs.sha256. Sections 12–15, Figure 1, the introduction and the reproducibility material contain the main changes. This is a research draft developed with AI assistance as described in the AI Declaration. The tests concern finite instances. They do not establish the unbounded theorems, priority or independent human review.

## Proof checks and boundaries

- The length L, the effective length v and the numbers L+1−e and v+1−e need not agree. The inverse tests require minimal endpoints. At m = L+1 with two omissions, the shortest-prefix argument supplies the regularity needed for the penultimate rank test.
- The code for full progressions uses both denominator grids. The real-error metric acts on binomially normalized entries. The relative noise model in Section 13 acts on the two positive polynomial evaluations. The threshold and nearest-point rules are distinct.
- The mapping cone estimate compares both rings on the retained variables before restoring the omitted variables on the target. The restricted rank calculation includes wedge size zero and uses the cutoff change only in the surjective range.
- The projective computation keeps the length coordinate. The two-endpoint algebra has rank v over its parameters when the gcd is one. Its Euler characteristic differs from the one for the numerical cone. The proof uses this rank explicitly.
- In Section 15 the hypothesis on the Hilbert series of B/A and the Cohen–Macaulay hypotheses are essential to the argument. The maximum in Theorem 15.2 is for a class allowing nonreduced rings. The auxiliary grading prevents all higher differentials in its attaining example. Scrolls and glued segments have separate semigroup proofs. No general claim for arbitrary toric varieties is made.

## Executed checks

Run the commands below after python3 -B in checks. The output of each new test is archived under the same stem with the extension .txt. Use Python with assertions enabled.

| Script | Coverage |
|---|---|
| inverse_test.py | 814 full-progression words at lengths 4–40 with entry and distance checks. 6,970 endpoint pairs of local and cone tables from actual exponents, lengths 4–8 over Q and F2, steps 1 and 2 where admissible. The tables differed in 506 pairs. Tests the greatest proper polynomial, detectors and the finite bound in both eligible ranges. Tests 252 synthetic triangle samples, 120 full tables of length 120, 3,366 argument and point combinations near the noise threshold, and the stated finite certificate. |
| stability_test.py | Next-cost and monotonicity checks at v = 7–100. 15,296 restricted Koszul rank inequalities using all subsets for L = 4–7 over Q and L = 4–8 over F2. |
| higher_test.py | 359 projective curves covering every eligible segment subset through v = 7 over Q and v = 8 over F2. 32 full scrolls and 73 single deletions, including 38 reversals, plus two examples with two omissions. The example of lengths (4,1) gives (1,9,18,15,6,1) against (1,10,20,15,4) over both fields. |
| extremal_test.py | 5,065 feasible triples in the grid p ≤ 25 and t,r ≤ 20. Direct graded multiplication and Koszul ranks for 108 maximal constructions and 108 other pair assignments. Also 960 Hilbert function values from enumerating the quotient lattice of two glued segments. |

The projective test reduces by a regular endpoint. In the two-variable decomposition, generators have degree at most v/g−1 and adjacent least common multiples have degree at most 2(v/g−1). Taking endpoint homology first therefore justifies the coefficient cutoff 2v. In the scroll and graded extension computations the reduced exact sequence bounds regularity by two. The outgoing differential to coefficient degree three is included. For gluing the numerical check concerns Hilbert functions. The proof of the resolution formula uses a regular binomial.

The R05 tests profiles_test.py, check_support.py and ranks.py ran again and matched their logs. The rerun of check_envelope.py 4 5 6 7 is in audit/check_envelope_4_7.txt. The larger check_envelope.txt, fixed.txt and phases.txt are inherited R05 logs. They are not claimed as complete R06 reruns.

## Production and external checks

Python 3.12.14, pdfTeX 1.40.26 and PyMuPDF 1.26.6 were used. The modular and expanded sources were built in separate directories with three passes each. Both results matched the distributed PDF byte for byte. The build and layout records accompany the bundle. The layout check renders all pages and validates internal destinations, text bounds, labels and citation keys. External destinations are counted only.

The Brodmann–Schenzel and Gimenez–Srinivasan references give background on almost minimal degree and gluing. The new proofs are self-contained on these points. The external bibliography service did not complete authentication, and access to Crossref and arXiv was unavailable. Recheck these two records and the related literature, particularly projections, pinched Veronese rings and extremal Betti numbers, before a priority claim or submission. The release of the Lean proof concerns only the original interval inequality for tangent cones. No new Lean build, submission, email or Zenodo deposit was made.
