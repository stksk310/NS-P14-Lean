# R07 verification record

## Provenance and scope

The base is R06 at [7ba4c31794784add0722f91d850893f75aca685f](https://github.com/stksk310/NS-P14-Lean/tree/7ba4c31794784add0722f91d850893f75aca685f/preprints/R06). The three original files match the input digests in audit/inputs.sha256. References to sections and theorem numbers below use the full manuscript. The two reading editions are generated from shared source with adjusted introductions, local numbering, declarations and bibliographies.

The original interval comparison in Corollary 1.2 is covered by the earlier Lean release. No new formal verification was run. The remaining claims rely on the mathematical arguments in the manuscript, including the explicitly identified integer calculations in §18.4. The code and proofs were developed with AI assistance. These checks do not establish priority or constitute independent human peer review.

## Proof dependencies and boundary checks

| Statement | What to check |
|---|---|
| Lemma 3.4 | At each successive cut the newly chosen products are independent in the indicated quotient. Triangular minors count their contribution. In §6 the first extra term comes from the endpoint module. In §16 the sum starts at the first cut. |
| Theorem 11.3 | Divide the indices by their gcd g before measuring the number of missing normalized positions. The strict length inequality controls the step. The source becomes periodic at M. When tracking the completion as well, begin a block of length L at max(M,L+1). For I = {0,5}, m = 3 and 8 give the same source and different completions. The implementation exposes this distinction as with_target. |
| Theorems 14.1 and 14.3 | Relative error is per argument. The exact threshold for zero versus positive omissions follows from convexity on an integer interval and an attained proper maximum. The counting guarantee for a positive density is sufficient. The sharp asymptotic statement concerns sublinear counts. The two affine bounds and the finite error term all use the same binomial identity (13.4). |
| Theorems 16.2, 17.2 and 17.3 | The simultaneous maximum permits nilpotents. The integral criterion requires geometric integrality and the stated hypotheses on the extension. The exceptional small cases have degrees 6 and 9. The forced minors use full rank for every nonzero row combination after passing to the algebraic closure. The product elimination for the cubic scrolls uses integer coefficients equal to one. The midpoint test concerns the specified family. |
| Theorems 18.1 and 18.2 | The pair-sum hypothesis supplies both neighboring letters and makes the quotient of the complete projective ring by the retained one concentrated in degree one. In the block calculation the kernel starts in degree two. Products into degree three separate into the two types of adjacent row counts, including in characteristic two. The kernel on the projective line has h summands of degree minus one. The block formula is attained for all lengths in its range. The global statement for two omissions has only been checked through length ten. |
| Theorem 18.3 | For L at least ten the price of a nonzero final rank rules out maximizing the first rank. A single explicit block supplies the competitor. Lengths six through nine use the finite certificates below. The theorem concerns the tangent cone. The local obstruction at length nine has its own table. |

## Computations

Run in checks with python3 -B and assertions enabled, with the command arguments below. Output files use the script stem except where indicated. All new checks use integer or rational arithmetic or explicitly specified prime fields. Rounded output is only for display.

| Command after python3 -B | Coverage |
|---|---|
| cutoff_test.py | 745 direct period comparisons in characteristic two, including 32 nonprimitive inputs. The separate completion example was also run over the rationals and in characteristic three. |
| noise_test.py | 2,916 direct arithmetic evaluations and 1,701 nonempty rational menus. The four displayed rows in §14.1, 300 extreme perturbations, the integral collision and the exact length-seven two-argument test in characteristic two. |
| inverse_test.py and stability_test.py | The R06 inverse tests with the revised finite certificate. 6,970 pairs of local and cone tables, 15,296 restricted rank inequalities, triangle and threshold tests and the cost gap through v = 100. |
| scroll_test.py | The integer singleton counts to 63, the exceptional table in characteristics zero and two, and the component counts 595, 1,785 and 3,738. |
| higher_test.py and extremal_test.py | 359 segment rings, 32 full scrolls and 73 single deletions, 5,065 feasible parameter triples, 216 direct algebra tests and 960 Hilbert function checks for gluing. |
| block_test.py | 112 pairs of local and cone computations for t from one to four, including reflections, through h = 8 over the rationals and h = 9 in characteristics two and three. |
| layers_test.py | Fast versus direct enumeration in every layer for L from 3 to 6 over the rationals and in characteristic two. Further characteristic-two frontiers through L = 10 and numerical witness checks. |
| units.py 9,3 6,3 7,3 8,3 5,2 6,2 7,2 8,2 9,2 | units.txt. Both step conventions. A second run reproduced this file byte for byte after separating the two cutoffs. |
| units.py 10,2 10,3 | units10.txt. Both step conventions. Together the two files record 20,181 table evaluations and 148,685 matrices with repeats across step conventions. |
| torsion_test.py | Explicit divisor complexes in numerical degrees 63 and 79, integer bounds and direct checks over the rationals and the fields of two and three elements. Also the price formula for L = 10, 11, 12 in characteristic two. |

The all-field certificate computes a rational lower vector and bounds each possible rank loss by counting nonunit pivots after integral column operations and, where needed, transposition. It checks domination of every upper vector by one of the undominated lower vectors. Thus each of those extremal vectors has an all-field witness even when individual tables change in characteristic two. This does not require a Smith normal form or an assertion of characteristic independence for arbitrary lists.

The older profiles_test.py, check_support.py and ranks.py ran again. The new output of check_envelope.py 4 5 6 7 is in audit/check_envelope_4_7.txt. Files checks/check_envelope.txt, checks/phases.txt and checks/fixed.txt are inherited logs from R06. The older library in endpoint_min.py is deliberately retained for regression checks. Use layers.py for the shorter bound.

## Production checks and open review

Python 3.12.14, pdfTeX 1.40.26 and PyMuPDF 1.26.6 were used. See audit/build.txt, audit/editions.txt and audit/layout.txt. The modular and expanded full manuscripts built in clean directories with three passes each and produced identical bytes. Both focused editions were compiled from source. Layout checks rendered all pages, inspected page bounds and internal destinations, and compared citation keys and references. External links were counted only.

The added references to Eagon–Northcott and Eisenbud–Harris are for the determinantal complex and the classification of varieties of minimal degree. The external literature service repeatedly requested authentication and the Crossref connection was blocked by the network proxy. External metadata and the prior literature have not been independently rechecked in this round. In particular check the two added records, the inherited Brodmann–Schenzel and Gimenez–Srinivasan records, and overlap with work on projections and syzygies of monomial curves before submission. No journal submission, email, Lean release or Zenodo update is part of R07.
