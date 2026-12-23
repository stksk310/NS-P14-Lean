# 付録A 形式証明との対応

主定理は `NSP14/Main.lean` の `NSP14.NumericalSemigroup.p14_totalBetti_le_intervalCompletion` である。
本稿の議論とLeanの証明は、大筋で同じ順に進むが、次の点が異なる。

| 本稿 | Leanでの証明 |
|---|---|
| 2.2節の引用定理 | 必要な形をすべてLean内で証明している |
| 命題 4.5 の第二の上界 | \(\sum_p(L_p-2)_+\) を証明している。本稿の \(\sum_p\lfloor(L_p-1)/2\rfloor_+\) はそれより強く、Leanにはない |
| 命題 5.2（\(e=3\)） | 同じ経路。\(R\le\binom{u-3}2\) を証明している |
| 補題 6.3（残る語の長さ） | 同じ経路。純語も Savchev–Chen で処理している |
| 補題 6.5（\(e=4\)、\(u=5,\ldots,8\)） | **別の筋道**。Leanでは差 \((a,b)\) の組ごとに場合分けする。本稿の議論はLeanでは未確認 |
| 6.5節の \((a,b)=(1,3)\) | **別の筋道**。Leanではすべての \(m\ge6\) で九つの生成元を求める。\(m\) が4の倍数の場合だけを6個の生成元で扱う本稿の議論はLeanでは未確認 |
| 補題 7.2 の (7.2) | 本稿の書き方は [Sa] による。V06では集合の間の単射で示していた |
| 補題 7.4 の (7.6) | 本稿では (2.9) を lex 商に使って導いた。V06では単項式の親子関係を直接数えていた |
| 系 1.2 の左の不等式と等号 | 主定理の宣言には含まれない |

Leanと同じ筋道による6.4節と6.5節の証明は、リポジトリの `proof_sharp_v7/lean_route/` に残した。

本稿の改訂ではLeanのソースを変更しておらず、再ビルドもしていない。
Leanについての記述は、リポジトリの記録 `docs/RUN19_PAPER_CORRESPONDENCE_JA.md` とソースの宣言、最終監査の記録に基づく。

# 付録B V06からの変更

数学的な変更は次のとおりである。

1. \(e=3\) の狭い幅を直接証明し、Lan–Tu–Vu の定理の引用を不要にした（5.3節）。
2. 端点ソークルの上界に \(\sum_p\lfloor(L_p-1)/2\rfloor_+\) を加えた（命題 4.5）。以前の \(u\max(H_x-2,0)\) は不要になった。
3. 残る純語の長さの評価を、最大公約数による場合分けから Savchev–Chen の定理に統一した（補題 6.3）。
4. \(u=5\)（\(e=4\)）で \(R=0\) を使い、第2–4行の上界を \((24,13,2)\) から \((17,7,0)\) に改めた。
5. \(e=4\)、\(u=6,7,8\) の第1行を、差の組ごとの表から、端点ソークルの寄与を数える一つの議論に替えた（補題 6.5）。幅4の最後の族では、一般のイニシャルイデアルの議論と \(m\) の剰余ごとの表をやめ、\(m\) が4の倍数の場合だけを6個の生成元で扱った（6.5節）。
6. 一つだけ欠ける場合の補正の評価を、集合の間の単射から二項係数の不等式 (7.2) に替えた。
7. 密な場合の \(\mathcal K\) の評価を、調和評価 (2.9) の再利用に替えた。
8. 幅だけによる上界（系 1.2）を加えた。

このほか、導入、例、図、各節の着想を加え、記号を整理した。V06にあった「Leanは未完」という記述は、その後の完成に合わせて改めた。

# 参考文献

- **[BHP, EK]** A. M. Bigatti (1993)、H. A. Hulett (1993)、K. Pardue (1996) による lex イデアルの最大性と、S. Eliahou, M. Kervaire, *Minimal resolutions of some monomial ideals*, J. Algebra **129** (1990). 本稿で使う形は [JV] に従う。
- **[Ca]** G. Caviglia, *A hyperplane restriction theorem and applications to reductions of ideals*, Proc. Amer. Math. Soc. Ser. B **9** (2022), 325–335.
- **[CMS]** G. Caviglia, A. Moscariello, A. Sammartano, *Bounds for syzygies of monomial curves*, Proc. Amer. Math. Soc. **152** (2024), 3665–3678. arXiv:2307.05770.
- **[De]** M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, Combinatorial and Additive Number Theory, Springer Proc. Math. Stat. **101** (2014), 39–41.
- **[Green]** M. Green, *Restrictions of linear series to hyperplanes, and some results of Macaulay and Gotzmann*, Lecture Notes in Math. **1389** (1989). 本稿で使う形は [Ca] に従う。
- **[GSS]** P. Gimenez, I. Sengupta, H. Srinivasan, *Minimal graded free resolutions for monomial curves defined by arithmetic sequences*, J. Algebra **388** (2013), 294–310. arXiv:1108.3203.
- **[HS]** J. Herzog, D. I. Stamate, *On the defining equations of the tangent cone of a numerical semigroup ring*, J. Algebra **418** (2014), 8–28. arXiv:1308.4644.
- **[JV]** M. Juhnke-Kubitzke, L. Venturello, *Graded Betti numbers of balanced simplicial complexes*, Acta Math. Vietnam. **46** (2021), 839–871.
- **[Kneser]** M. Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. **58** (1953). 本稿で使う形の証明は [De] にある。
- **[LTV]** N. P. H. Lan, N. C. Tu, T. Vu, *Betti numbers of the tangent cones of monomial space curves*, Acta Math. Vietnam. **49** (2024), 347–365. arXiv:2307.05589.
- **[MS]** A. Moscariello, A. Sammartano, *Open problems on relations of numerical semigroups*, Springer Proc. Math. Stat. **477** (2025), 365–380. arXiv:2406.00790.
- **[Sa]** K. Sato, *Betti numbers of numerical semigroup tangent cones and interval completion*, 2026. [doi:10.5281/zenodo.25180770](https://doi.org/10.5281/zenodo.25180770).
- **[SC]** S. Savchev, F. Chen, *Long zero-free sequences in finite cyclic groups*, Discrete Math. **307** (2007), 2671–2679.

# 作成について

本稿は、V06とLeanの記録を土台に、Claude Opus 5.6（Anthropic）が改訂の文章、図、検算用プログラムを作成したものである。
著者による全文の確認は、公開の前に行う必要がある。もとの証明の作成におけるAIの利用については、[Sa] の記載を参照されたい。

