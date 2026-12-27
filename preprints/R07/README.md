# Extremal syzygies of numerical semigroups · R07

[Core PDF](NS-P14-R07-Core.pdf) · [Geometry PDF](NS-P14-R07-Geometry.pdf) · [Standalone TeX](NS-P14-R07.tex)

Keisuke Sato · English research draft

[Full text](NS-P14-R07.pdf) · [Complete source and checks](NS-P14-R07.zip) · [日本語の案内](README_JA.md) · [Verification record](verification.md)

There are three reading options derived from the same mathematical source. The full text includes both shorter versions and the additional results below. The shorter editions overlap with the full manuscript and are intended for review.

| Edition | Pages | Main questions |
|---|---:|---|
| Core | 33 | What happens to each syzygy rank on completing an arithmetic progression? How small can the gaps be? |
| Geometry | 10 | Which projections preserve comparison? How much can the number of equations grow for domains? |
| Complete | 66 | All of the above plus inverse results, stability, multiple omissions, finite frontiers and characteristic dependence |

## A route through the new results

* Lemma 3.4 uses successive linear sections to estimate one Koszul differential. It applies both to numerical sources and to the attaining algebras in Theorem 16.2.
* Theorem 11.3 reduces fixed-length questions to finitely many multiplicities and steps for every number of omissions. The bound is per input list. The number of lists and the matrices themselves can be large.
* Sections 13–14 derive an exact two-argument reduction for testing completeness at finite length and give a positive-density certificate for counting omissions. At length seven two different counts produce the same cone polynomial.
* Section 17 treats geometrically integral extensions. The support criterion suffices through codimension three. Cubic scrolls give a failure in codimension four. For the stated monomial midpoint family the comparison holds through five rows and fails from six on.
* Section 18 computes the optimum for each list with full pair sums. A scroll calculation evaluates it for a block of any size. Three omissions preclude a greatest cone vector at every length at least six. The all-field finite calculations use rank bounds by integral elimination. The final example detects a characteristic-two jump.

## Reproduction

In the extracted directory, run the following commands with Python 3 and assertions enabled. The first line uses GNU coreutils. Export and edition generation expect fresh names.

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B rebuild.py --export NS-P14-R07.tex
python3 -B rebuild.py
python3 -B editions.py reading
python3 -B audit/layout.py reading
~~~

The modular files are the complete source. The export command concatenates them. The two PDF builds use pdfLaTeX with AMS, Latin Modern, geometry, microtype, mathtools, xcolor, TikZ and hyperref. The optional layout check uses PyMuPDF. The build and reading-edition hashes are in audit. Font or engine versions can change the PDF bytes.

Run these examples in the extracted checks directory. The first command calculates an optimal pair and exact tolerance. The next two calculate a frontier in characteristic two and certify the same problem in all characteristics. The last explores the ambiguity of counting omissions.

~~~sh
python3 -B noise.py 100 1 2 3
python3 -B layers.py 9 3 --prime 2
python3 -B units.py 9,3
python3 -B noise.py 7 1 2 --all-layers
~~~

All new calculations use the Python standard library. SymPy is needed for the older exact phase diagrams. See the verification record for coverage, commands and limits. The existing [Lean release](https://doi.org/10.5281/zenodo.24280890) covers the original interval inequality for tangent cones. The extensions in this draft are mathematical proofs with explicit finite computations where indicated. The work has not received independent human verification.
