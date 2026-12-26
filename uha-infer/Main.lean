import UHAInfer
/-! 実行: uhainfer model.txt samples.txt [--labels]
    各入力の判定クラスを 1 行ずつ出力する (証明書を通らない入力は REJECT)。
    License: Apache 2.0  Copyright (c) 2026 Takeo Yamamoto -/
open UHA.Infer

abbrev P := StateT (List Int) (Except String)

def int : P Int := do
  match (← get) with
  | a :: t => set t; pure a
  | [] => throw "入力が途中で終わっています"

def nat : P Nat := do
  let v ← int
  if v < 0 then throw "負の値は指定できません" else pure v.toNat

def rep {α : Type} (n : Nat) (p : P α) : P (List α) := (List.range n).mapM fun _ => p
def cplx : P (C Int) := return ⟨← int, ← int⟩

def layer : P (Layer Int) := do
  let act ← match (← nat) with
    | 0 => pure Act.id
    | 1 => pure Act.square
    | _ => throw "不明な活性化関数"
  let rows ← nat
  let cols ← nat
  let W ← rep rows (rep cols cplx)
  let b ← rep rows cplx
  pure ⟨W, b, act⟩

def parseInt (t : String) : IO Int :=
  match t.toInt? with
  | some v => pure v
  | none => throw <| IO.userError s!"整数ではありません: {t}"

def load (path : String) : IO (List Int) := do
  let s ← IO.FS.readFile path
  let words := ((s.split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")
  words.mapM parseInt

def run {α : Type} (p : P α) (l : List Int) : IO α :=
  match p.run l with
  | .ok (a, []) => pure a
  | .ok _ => throw <| IO.userError "余分なデータがあります"
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let (mf, sf, labelled) ← match args with
    | [m, s] => pure (m, s, false)
    | [m, s, "--labels"] => pure (m, s, true)
    | _ => IO.eprintln "usage: uhainfer model.txt samples.txt [--labels]"; return 2
  let (n, B, m) ← run (do
    let n ← nat; let B ← nat; let k ← nat
    let m ← rep k layer
    pure (n, B, m)) (← load mf)
  let samples ← run (do
    let c ← nat
    rep c (do
      let x ← rep n cplx
      let y ← if labelled then some <$> nat else pure none
      pure (x, y))) (← load sf)
  let mut ok := 0
  for (x, y) in samples do
    match infer m n B x with
    | some k =>
      IO.println s!"{k}"
      if y == some k then ok := ok + 1
    | none => IO.println "REJECT"
  if labelled then IO.eprintln s!"正解 {ok} / {samples.length}"
  return 0
