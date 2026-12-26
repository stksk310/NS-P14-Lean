# NS-P14 · R04 research draft

**Keisuke Sato, _Syzygy ranks and extremal Betti numbers of numerical semigroups_**

[Manuscript (PDF, 26 pages)](NS-P14-R04.pdf) · [Standalone LaTeX](NS-P14-R04.tex) · [Full source and checks (ZIP)](NS-P14-R04.zip)

The archive includes the modular LaTeX sources, a build script, a Japanese guide, verification notes, Python checks and saved results. The [Lean release](https://doi.org/10.5281/zenodo.24280890) verifies the interval-completion inequality for tangent cones in Corollary 1.2. The stronger results in this draft have not been formalized in that release.

The [R02 provisional preprint](https://github.com/stksk310/NS-P14-Lean/blob/99085f7aa8e66214e8fb49dcba16410e4cb1150e/preprints/NS-P14-R02-provisional.pdf) remains available separately.

## Sharp gaps with both endpoints retained

[Proof draft (PDF, 10 pages)](endpoint-gaps/NS-P14-endpoint-gaps.pdf) · [LaTeX](endpoint-gaps/NS-P14-endpoint-gaps.tex) · [Source and checks (ZIP)](endpoint-gaps/NS-P14-endpoint-gaps.zip) · [日本語解説と再現手順](endpoint-gaps/)

This separate note gives a proof of the binomial identity proposed below and classifies its minimizers over any field, both for the local ring and for the tangent cone. Only the appendix on the first two Betti numbers uses a finite computation. The extensions have not been formalized in Lean or independently peer reviewed.

## The total Betti gap with both endpoints retained

[Proof draft (PDF, 8 pages)](total-gap/NS-P14-total-gap.pdf) · [LaTeX](total-gap/NS-P14-total-gap.tex) · [Source and checks (ZIP)](total-gap/NS-P14-total-gap.zip) · [日本語解説と再現手順](total-gap/)

The second companion addresses the sum left open in the first. It gives a closed formula and classifies all minimizers for fixed target embedding dimension at least five. It also solves the sum problem at prescribed short progressions. Its proof uses the first companion without the computational appendix. This is a research draft pending independent review and Lean verification.

## Original follow-up conjecture

[Japanese research note](follow-up/NS-P14-gap-probe-JA.md) · [Note, scripts and results (ZIP)](follow-up/NS-P14-gap-probe.zip)

The follow-up explores a binomial formula for the fixed-endpoint gaps in Section 8. This earlier note states the general formula as a conjecture and records finite checks for v = 4 through 9 over the rationals and the field of two elements. It is separate from R04.

## ファイルの確認と展開

上の別冊2本の配布物は各ディレクトリの `SHA256SUMS` で照合できます。再現手順は [次数別の最小差](endpoint-gaps/) と [全次数の総和](total-gap/) にあります。

R04 本体と最初の探索メモの照合と展開には、このディレクトリで次のコマンドを実行します。

```sh
sha256sum -c SHA256SUMS
unzip NS-P14-R04.zip
unzip follow-up/NS-P14-gap-probe.zip
(cd P14-R04 && sha256sum -c SHA256SUMS)
```

R04の再現手順は展開後の `P14-R04/README_JA.md` にあります。別紙の予想の検算は `gap-probe` 内で `python3 -B check.py` を実行してください。
