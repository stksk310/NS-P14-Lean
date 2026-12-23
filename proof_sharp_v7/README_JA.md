# P14 証明原稿 V07

V06（`proof_sharp_v6/`）を土台に、Lean化で見つかった改良を紙の証明へ戻し、導入・着想・例・図を加えた日本語原稿である。V06は変更していない。

- `NS_P14_SHARP_PROOF_V07_JA.md` / `.pdf`：本文
- `chapters/`：本文の元。編集はここで行う
- `alternates/`：狭い幅の小さい場合（6.4節、6.5節）を短くする差し替え候補。本文には未採用で、Leanでは未確認
- `figures/`：図と、それを作る `make_figures.py`
- `checks/verify_v07.py`：式の恒等式、表、例、式番号と補題番号の参照の検算。有限範囲の数値確認と記号計算であり、証明の代わりではない
- `checks/build.py`：章をつないで本文とPDFを作る（pandoc、xelatex、Noto CJK フォントが必要）

V06からの数学的な変更は本文の付録B、Leanとの違いは付録Aにまとめた。
Leanのソースは変更しておらず、この改訂では再ビルドもしていない。
