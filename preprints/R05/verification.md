# R05 verification record

## Scope and provenance

R05 incorporates the English R04 manuscript and the endpoint and total gap notes. The source bundle records their SHA-256 digests in audit/inputs.sha256. The input files were left unchanged. The combined text does not rely on either earlier note for a proof. The statements, proofs and tests were developed with extensive AI assistance as described in the manuscript. This record documents internal checks. It does not establish priority or independent human verification.

## Changes in the proofs

- Sections 2–5 retain the arithmetic target, the comparison via Koszul homology and the multiplicity and endpoint estimates. Theorem 1.1 concerns each ring over its own minimal presentation.
- Section 6 treats several omissions by projected cycles, linear sections, growth of sumsets and the Hilbert function of the quotient. The large finite search in the earlier note is no longer a premise. Small cases are argued explicitly, including the extra cancellation for three letters. The inequalities at v = 5 use the actual three rows of (6.8). The two distinct gap vectors are essential.
- Section 7 treats edge and interior omissions separately. The edge calculation uses a multiplication pencil over an algebraic closure, permitting a one-dimensional zero scheme. The interior calculation keeps both the second differential and the map on Tor. The boundary m = v+2 has its own correction. No interior-only estimate is extended to the edges.
- Sections 8 and 9 derive all the independent and total minima from attainable vectors, distinguish positive objectives from ties on projections and compare the asymptotic costs with and without a required right endpoint.
- Section 10 adds the minimal set of vectors for monotone objectives, the exact cutoff for positive linear weights, its asymptotic scale and the two-root bound. The weights certificate uses a backward system of nonnegative multipliers and a forward construction. The last two entries require a modification for v > 15 and d < v−4.
- Section 11 retains the residue calculation for specified endpoints. The small table now follows over every field. The appendix distinguishes the original formalized interval result from the extensions in this manuscript.

## Correction to the earlier endpoint note

In the two-letter discussion of the first row with |2A| = 6, summing the earlier growth estimate yields

    W ≤ 2v − 3 + floor((v−5)²/4).

For even v this is v²/4 − v/2 + 3. For odd v it is v²/4 − v/2 + 13/4. The displayed uniform estimate in the earlier note dropped the extra quarter for odd v. This concerns the inference from that summation. The stronger growth estimate from |3A| ≥ 9 applies to all these pairs for v ≥ 10, independently of the cubic relations, by the determinant argument in Section 6. It gives W ≤ v²/4 − v + 7, which suffices throughout the affected old range v ≥ 16. R05 uses the latter proof directly. The extremal values are unchanged.

## Checks performed for this revision

All commands below run inside checks in the extracted source bundle. Logs are included beside the scripts. Python assertions must remain enabled.

| Command after python3 -B | Coverage |
|---|---|
| check_envelope.py | For v = 4 through 10, 493,619 endpoint library entries in characteristic two, reduced to 118,132 evaluations by grouping identical reduction tables. Checks the cone gaps against the fixed and variable lists, attainment and the central equality test. Also 1,060 single-deletion calculations on both rings with b = 1, over the rationals and characteristics 3 and 5 through v = 7, and characteristic 3 for v = 8 through 10. |
| fixed.py 4 5 6 7 | Checks the sum-gap minimizers including equality for fixed short progressions, using 624 single-deletion samples and 6,205 grouped characteristic-two evaluations. These overlap the preceding tests. |
| ranks.py | Direct binary matrix tests on the edge maps to v = 14 and the interior transpose to v = 12. Scalar estimates to v = 100. |
| profiles_test.py | Closed formulas, sums, central equivalences, dominance and coefficient sign changes for v = 4 through 100. Also checks representative rational weights. |
| check_support.py | Exact primal and dual constraints, complementary slackness, incomparability and the competing edge identity for v = 7 through 60. Positive witnesses also tested when v ≤ 32 or d ≤ 10 within that range. |
| phases.py 4 5 6 7 8 9 10 11 12 | Pairwise positive-root isolation with rational endpoints using SymPy 1.14.0. The rerun matched phases.txt. |

The grouping routine uses a shortest-length test before reusing a multiplication table for several progression steps. Cases that fail the test use residue calculations. The finite library concerns the endpoint problem. Checking its vectors against the unrestricted list is a consistency test on that subclass. All-field assertions and unbounded parameters rely on the arguments in the paper.

## Build

Python 3.12.14 and pdfTeX 1.40.26 were used. The modular source and its expansion were compiled three times each in separate temporary directories. Both files matched the archived PDF byte for byte with the local TeX installation. The build and layout logs are in audit. The layout check renders every page using PyMuPDF 1.26.6, checks text bounds, cross-references and citation keys, and validates internal destinations. External links are counted. No fresh external literature audit, Lean rebuild, journal submission or Zenodo deposit was performed.
