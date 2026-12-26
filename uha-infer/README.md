# UHA-DComplex-64 離散型複素数線形代数 推論AI

学習済みの複素重みを 64 ビット整数だけで推論し、結果がガウス整数 Z[i] 上の計算と
一致することを Lean 4 で証明したもの。コア Lean のみ (Mathlib 不要)。
License: Apache 2.0 / Copyright (c) 2026 Takeo Yamamoto

## ファイル
| ファイル | 内容 |
|---|---|
| UHAInfer.lean | 推論核と証明 |
| Weights.lean | 学習済み重みと、その重みに対する厳密性の定理 |
| Main.lean | Lean の実行プログラム |
| infer.cpp | C++20 版 |
| train.py | 学習と整数化 (NumPy)。model.txt などを再生成する |
| crosscheck.py | ランダムなモデルで Lean / C++ / 任意精度整数を照合 |
| model.txt, samples.txt, expected.txt | 重み、テスト入力 2000 件、参照出力 |

## 使い方
    lake build && lake build Weights
    g++ -O3 -std=c++20 infer.cpp -o infer
    ./infer model.txt samples.txt --labels
    .lake/build/bin/uhainfer model.txt samples.txt --labels
    python3 crosscheck.py

## モデル
層は y = act(Wx + b)。act は恒等写像か複素二乗 z*z。出力スコアは |y_k|^2、
判定は最大スコアのクラス (同点は小さい番号)。

## 証明していること
- scores_exact: 入力が ±B 以内で fits が真なら、64 ビットのスコアは Z[i] の値と一致する。
  途中の桁あふれは結果に影響しない (Z から Z/2^64 への写像が和と積を保つため)。
- infer_correct: infer が返すクラスは Z[i] 上の argmax で、スコアが最大である。
- infer_answers: 次元・入力範囲・fits を満たす入力には必ず答える。
  満たさない入力には答えない (REJECT)。
- demo_exact: 同梱の重みは B = 127 で上の条件を満たす。
sorry、独自の axiom、native_decide は使っていない。

## 測定結果 (Lean 4.36.0)
課題: 雑音を含む複素正弦波 16 点から周波数を判定 (±1〜±4 の 8 クラス)。
- 正解率: int8 重み 1579/2000 (78.95%)。浮動小数の学習結果は 79.05%、
  同じ入力に対する DFT 検波は 80.3%
- Lean と C++ の出力は参照実装と 2000 件すべて一致
- ランダム照合: 300 モデル・6000 入力 (回答 2881、拒否 3119) すべて一致

## 範囲外 (未対応)
- 小さな信号分類器の例であり、汎用の AI や言語モデルではない。
- 学習は Python の浮動小数で行う。学習と正解率は証明の対象外。
- 証明は Lean の定義に対するもの。C++ 版は照合試験のみ。
- 基底型は BitVec 64。ZMod (2^64) との橋渡し補題 (Mathlib が必要) は未作成。
- fits は上界による保守的な判定で、実際にはあふれないモデルを拒否することがある。
