# NS-P14 · R06

**Keisuke Sato · Extremal syzygies of numerical semigroups**  
English research draft · 56 pages · [Japanese guide](README_JA.md) · [Checks and limitations](verification.md)

[Paper](NS-P14-R06.pdf) · [Standalone LaTeX](NS-P14-R06.tex) · [Complete source, PDF, tests and records](NS-P14-R06.zip) · [Checksums](SHA256SUMS)

The paper compares the ranks in the minimal resolutions of a numerical semigroup ring and its tangent cone with those obtained by filling a containing arithmetic progression. Sections 1–11 include the interval comparison, sharp gaps and a finite list of extremizers for monotone objectives. Sections 12–15 ask what one can recover from the Betti numbers, how much survives deletion and what changes in higher dimension.

| Question | Result |
|---|---|
| Can one entry detect a full progression? | With both endpoints retained and length L ≥ 5, every Betti number in degrees 1 through L suffices. Two distinct entries on a full progression recover the residue. Theorems 12.1–12.2. |
| How stable is recovery? | A uniform bound after normalizing by the number of generators. For t = o(L), the supremal asymptotic relative tolerance for counting omissions is 1/11 at arguments 1 and 2, and 1/7 at 1 and 3. Figure 1 and Theorems 13.2–13.4. |
| What is the largest proper projective curve polynomial? | Exactly two candidate positions, 2 and v−2, coinciding at v = 4. Theorem 14.1. |
| Does the comparison survive in higher dimension? | An exact tail, simultaneous maxima and two numerical tests for a class of finite graded extensions, a classification on scrolls and sharp examples in all dimensions ≥ 2 by gluing. Theorem 15.2 allows nonreduced algebras. Corollaries 15.3–15.4 concern semigroup rings. |

## Try the formulas

Run here or in the checks directory of the extracted ZIP with Python 3.9 or later.

~~~sh
python3 -B decode.py 7 b1=24 b4=119
python3 -B scores.py 20 9437226 21510487893
python3 -B scores.py 20 9437226 5143451718604 --second 3
python3 -B extremal.py 3 2 3
python3 -B envelope.py 7 --z 1
python3 -B support.py 10 --d 3
python3 -B phases.py 7 11
~~~

The first example returns the residue m ≡ 5 mod 7. Both score examples use the greatest proper polynomial at length 20, with one omission. Supply raw Betti polynomial values, in increasing order of the arguments. The threshold estimate uses Theorem 13.4. The separate nearest-point estimate is asymptotic. Options --max-holes and --noise check the sufficient finite condition for the threshold when an upper bound and a relative error bound are known. The last command needs SymPy.

The [Lean release](https://doi.org/10.5281/zenodo.24280890) certifies the interval comparison for tangent cones. The new proofs are in the manuscript. The computational checks are supplementary. Independent review and a literature check of the higher-dimensional results are outstanding.

Run sha256sum -c SHA256SUMS and python3 -B rebuild.py at the root of the extracted bundle. PDF builds require pdfLaTeX with AMS, Latin Modern, microtype, hyperref, xcolor and TikZ.
