/-
  UHA-DComplex-64 離散型複素数線形代数 推論核
  License: Apache 2.0
  Copyright (c) 2026 Takeo Yamamoto

  コア Lean 4 のみ (Mathlib 不要)。

  構成
    * 数学上の意味   : ガウス整数 Z[i] (`C Int`)
    * 実行する計算   : 64 ビット (`C (BitVec 64)`)、2^64 を法とする
    * 保証           : 証明書 `certified` を通った入力では、64 ビット推論の
                       スコアと判定が Z[i] 上の値と一致する
-/
namespace UHA.Infer

/-! ## 1. 離散複素数 -/

structure C (α : Type) where
  re : α
  im : α
deriving DecidableEq, Repr, Inhabited

variable {α : Type}

namespace C
instance [Add α] : Add (C α) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance [Add α] [Sub α] [Mul α] : Mul (C α) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
def zero [OfNat α 0] : C α := ⟨0, 0⟩
def normSq [Add α] [Mul α] (x : C α) : α := x.re * x.re + x.im * x.im
def map {β : Type} (f : α → β) (x : C α) : C β := ⟨f x.re, f x.im⟩
end C

/-! ## 2. 線形代数と層 (Int でも BitVec 64 でも同じ定義) -/

inductive Act | id | square
deriving DecidableEq, Repr

structure Layer (α : Type) where
  W   : List (List (C α))
  b   : List (C α)
  act : Act

abbrev Model (α : Type) := List (Layer α)

section Ops
variable [Add α] [Sub α] [Mul α] [OfNat α 0]

def sum (l : List (C α)) : C α := l.foldr (· + ·) C.zero
def dot (w x : List (C α)) : C α := sum (List.zipWith (· * ·) w x)
def mulVec (W : List (List (C α))) (x : List (C α)) : List (C α) := W.map (dot · x)

def Act.apply : Act → C α → C α
  | .id,     z => z
  | .square, z => z * z

def Layer.apply (L : Layer α) (x : List (C α)) : List (C α) :=
  (List.zipWith (· + ·) (mulVec L.W x) L.b).map L.act.apply

def forward (m : Model α) (x : List (C α)) : List (C α) :=
  m.foldl (fun v L => L.apply v) x

/-- 出力スコア |y_k|^2 -/
def scores (m : Model α) (x : List (C α)) : List α := (forward m x).map C.normSq
end Ops

def Layer.map {β : Type} (f : α → β) (L : Layer α) : Layer β :=
  ⟨L.W.map (List.map (C.map f)), L.b.map (C.map f), L.act⟩

/-- 最大スコアの添字 (同点は小さい添字) -/
def argmax : List Int → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t =>
    let i := argmax (b :: t)
    if (b :: t).getD i 0 ≤ a then 0 else i + 1

theorem argmax_max (l : List Int) : ∀ y ∈ l, y ≤ l.getD (argmax l) 0 := by
  induction l using argmax.induct with
  | case1 => simp
  | case2 a => simp [argmax]
  | case3 a b t i h ih =>
    intro y hy
    have e : argmax (a :: b :: t) = 0 := by
      show (if (b :: t).getD i 0 ≤ a then 0 else i + 1) = 0
      rw [ite_eq_left h]
    rw [e, List.getD_cons_zero]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Int.le_refl _
    · exact Int.le_trans (ih y hy) h
  | case4 a b t i h ih =>
    intro y hy
    have e : argmax (a :: b :: t) = i + 1 := by
      show (if (b :: t).getD i 0 ≤ a then 0 else i + 1) = i + 1
      rw [ite_eq_right h]
    rw [e, List.getD_cons_succ]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Int.le_of_lt (Int.not_le.mp h)
    · exact ih y hy

/-! ## 3. 64 ビット計算は Z[i] の計算の像 (途中の桁あふれは無関係) -/

abbrev enc (x : Int) : BitVec 64 := BitVec.ofInt 64 x

theorem enc_add (a b : Int) : enc (a + b) = enc a + enc b := BitVec.ofInt_add ..
theorem enc_mul (a b : Int) : enc (a * b) = enc a * enc b := BitVec.ofInt_mul ..
theorem enc_sub (a b : Int) : enc (a - b) = enc a - enc b := by
  rw [Int.sub_eq_add_neg, enc_add, BitVec.sub_eq_add_neg]
  congr 1
  exact BitVec.ofInt_neg ..

theorem map_add (x y : C Int) : (x + y).map enc = x.map enc + y.map enc :=
  congr (congrArg C.mk (enc_add ..)) (enc_add ..)

theorem map_mul (x y : C Int) : (x * y).map enc = x.map enc * y.map enc := by
  have h1 : enc (x.re * y.re - x.im * y.im)
      = enc x.re * enc y.re - enc x.im * enc y.im := by
    rw [enc_sub, enc_mul, enc_mul]
  have h2 : enc (x.re * y.im + x.im * y.re)
      = enc x.re * enc y.im + enc x.im * enc y.re := by
    rw [enc_add, enc_mul, enc_mul]
  exact congr (congrArg C.mk h1) h2

theorem map_sum (l : List (C Int)) : (sum l).map enc = sum (l.map (C.map enc)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show (a + sum t).map enc = a.map enc + sum (t.map (C.map enc))
    rw [map_add, ih]

theorem map_zipWith (op : C Int → C Int → C Int)
    (op' : C (BitVec 64) → C (BitVec 64) → C (BitVec 64))
    (h : ∀ a b, (op a b).map enc = op' (a.map enc) (b.map enc))
    (l r : List (C Int)) :
    (List.zipWith op l r).map (C.map enc)
      = List.zipWith op' (l.map (C.map enc)) (r.map (C.map enc)) := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    cases r with
    | nil => simp
    | cons b s => simp [h, ih]

theorem map_dot (w x : List (C Int)) :
    (dot w x).map enc = dot (w.map (C.map enc)) (x.map (C.map enc)) := by
  unfold dot
  rw [map_sum, map_zipWith _ _ map_mul]

theorem map_act (a : Act) (z : C Int) : (a.apply z).map enc = a.apply (z.map enc) := by
  cases a
  · rfl
  · exact map_mul z z

theorem map_layer (L : Layer Int) (x : List (C Int)) :
    (L.apply x).map (C.map enc) = (L.map enc).apply (x.map (C.map enc)) := by
  have hv : (mulVec L.W x).map (C.map enc)
      = mulVec (L.W.map (List.map (C.map enc))) (x.map (C.map enc)) := by
    simp [mulVec, map_dot]
  unfold Layer.apply Layer.map
  simp only
  rw [← hv, ← map_zipWith _ _ map_add]
  simp [map_act]

theorem map_forward (m : Model Int) (x : List (C Int)) :
    (forward m x).map (C.map enc) = forward (m.map (Layer.map enc)) (x.map (C.map enc)) := by
  induction m generalizing x with
  | nil => rfl
  | cons L t ih =>
    show (forward t (L.apply x)).map (C.map enc)
      = forward (t.map (Layer.map enc)) ((L.map enc).apply (x.map (C.map enc)))
    rw [ih, map_layer]

/-! ## 4. 大きさの上界 -/

def Bounded (B : Nat) (z : C Int) : Prop := z.re.natAbs ≤ B ∧ z.im.natAbs ≤ B

instance (B z) : Decidable (Bounded B z) := inferInstanceAs (Decidable (_ ∧ _))

theorem Bounded.mono {A B z} (h : Bounded A z) (le : A ≤ B) : Bounded B z :=
  ⟨Nat.le_trans h.1 le, Nat.le_trans h.2 le⟩

def maxL (l : List Nat) : Nat := l.foldr Nat.max 0

theorem le_maxL {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ maxL l := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- 行の L1 ノルム Σ(|re| + |im|) -/
def rowL1 (w : List (C Int)) : Nat :=
  w.foldr (fun z s => z.re.natAbs + z.im.natAbs + s) 0

theorem dot_bounded (B : Nat) (w x : List (C Int)) (hx : ∀ z ∈ x, Bounded B z) :
    Bounded (rowL1 w * B) (dot w x) := by
  induction w generalizing x with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons a t ih =>
    cases x with
    | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | cons c s =>
      have hc := hx c (List.mem_cons_self ..)
      have hs := ih s (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      have e : rowL1 (a :: t) * B
          = (a.re.natAbs * B + a.im.natAbs * B) + rowL1 t * B := by
        show (a.re.natAbs + a.im.natAbs + rowL1 t) * B = _
        rw [Nat.add_mul, Nat.add_mul]
      have m1 : (a.re * c.re).natAbs ≤ a.re.natAbs * B := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hc.1
      have m2 : (a.im * c.im).natAbs ≤ a.im.natAbs * B := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hc.2
      have m3 : (a.re * c.im).natAbs ≤ a.re.natAbs * B := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hc.2
      have m4 : (a.im * c.re).natAbs ≤ a.im.natAbs * B := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hc.1
      rw [e]
      refine ⟨?_, ?_⟩
      · show ((a.re * c.re - a.im * c.im) + (dot t s).re).natAbs ≤ _
        have h1 := hs.1
        omega
      · show ((a.re * c.im + a.im * c.re) + (dot t s).im).natAbs ≤ _
        have h2 := hs.2
        omega

def actBound : Act → Nat → Nat
  | .id,     A => A
  | .square, A => 2 * (A * A)

theorem act_bounded (a : Act) (A : Nat) (z : C Int) (h : Bounded A z) :
    Bounded (actBound a A) (a.apply z) := by
  cases a
  · exact h
  · have m1 : (z.re * z.re).natAbs ≤ A * A := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul h.1 h.1
    have m2 : (z.im * z.im).natAbs ≤ A * A := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul h.2 h.2
    have m3 : (z.re * z.im).natAbs ≤ A * A := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul h.1 h.2
    have m4 : (z.im * z.re).natAbs ≤ A * A := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul h.2 h.1
    refine ⟨?_, ?_⟩
    · show (z.re * z.re - z.im * z.im).natAbs ≤ 2 * (A * A)
      omega
    · show (z.re * z.im + z.im * z.re).natAbs ≤ 2 * (A * A)
      omega

def linBound (L : Layer Int) (B : Nat) : Nat :=
  maxL (List.zipWith (fun w c => rowL1 w * B + Nat.max c.re.natAbs c.im.natAbs) L.W L.b)

def layerBound (L : Layer Int) (B : Nat) : Nat := actBound L.act (linBound L B)

theorem lin_bounded (B : Nat) (x : List (C Int)) (hx : ∀ z ∈ x, Bounded B z)
    (W : List (List (C Int))) (b : List (C Int)) :
    ∀ z ∈ List.zipWith (· + ·) (mulVec W x) b,
      Bounded (maxL (List.zipWith
        (fun w c => rowL1 w * B + Nat.max c.re.natAbs c.im.natAbs) W b)) z := by
  induction W generalizing b with
  | nil => simp [mulVec]
  | cons w t ih =>
    cases b with
    | nil => simp [mulVec]
    | cons c s =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · have hd := dot_bounded B w x hx
        have hc1 : c.re.natAbs ≤ Nat.max c.re.natAbs c.im.natAbs := Nat.le_max_left ..
        have hc2 : c.im.natAbs ≤ Nat.max c.re.natAbs c.im.natAbs := Nat.le_max_right ..
        refine Bounded.mono (A := rowL1 w * B + Nat.max c.re.natAbs c.im.natAbs)
          ⟨?_, ?_⟩ (Nat.le_max_left ..)
        · show ((dot w x).re + c.re).natAbs ≤ _
          have := hd.1
          omega
        · show ((dot w x).im + c.im).natAbs ≤ _
          have := hd.2
          omega
      · exact Bounded.mono (ih s z hz) (Nat.le_max_right ..)

theorem layer_bounded (L : Layer Int) (B : Nat) (x : List (C Int))
    (hx : ∀ z ∈ x, Bounded B z) : ∀ z ∈ L.apply x, Bounded (layerBound L B) z := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact act_bounded _ _ _ (lin_bounded B x hx L.W L.b y hy)

def modelBound (m : Model Int) (B : Nat) : Nat := m.foldl (fun A L => layerBound L A) B

theorem forward_bounded (m : Model Int) (B : Nat) (x : List (C Int))
    (hx : ∀ z ∈ x, Bounded B z) : ∀ z ∈ forward m x, Bounded (modelBound m B) z := by
  induction m generalizing x B with
  | nil => exact hx
  | cons L t ih => exact ih _ _ (layer_bounded L B x hx)

/-! ## 5. 証明書と推論 (条件を満たさなければ答えない) -/

/-- 層の次元が合っているか。`n` は入力次元 -/
def wellShaped : Nat → Model Int → Bool
  | n, [] => decide (0 < n)
  | n, L :: t =>
    L.W.all (fun w => w.length == n) && L.b.length == L.W.length && wellShaped L.W.length t

/-- 出力スコアが符号付き 64 ビットに収まることの判定 -/
def fits (m : Model Int) (B : Nat) : Bool :=
  decide (2 * (modelBound m B * modelBound m B) < 2 ^ 63)

def certified (m : Model Int) (n B : Nat) (x : List (C Int)) : Bool :=
  wellShaped n m && x.length == n && x.all (fun z => decide (Bounded B z)) && fits m B

/-- 64 ビットで計算し、符号付き整数として読んだスコア -/
def scores64 (m : Model (BitVec 64)) (x : List (C (BitVec 64))) : List Int :=
  (scores m x).map BitVec.toInt

def infer (m : Model Int) (n B : Nat) (x : List (C Int)) : Option Nat :=
  if certified m n B x then
    some (argmax (scores64 (m.map (Layer.map enc)) (x.map (C.map enc))))
  else none

theorem toInt_enc (s : Int) (h : s.natAbs < 2 ^ 63) : (enc s).toInt = s := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem normSq_enc (z : C Int) : C.normSq (z.map enc) = enc (C.normSq z) := by
  simp only [C.normSq, C.map, enc_add, enc_mul]

/-- 主定理 1: 64 ビットのスコアは Z[i] 上のスコアと一致する -/
theorem scores_exact (m : Model Int) (B : Nat) (x : List (C Int))
    (hx : ∀ z ∈ x, Bounded B z) (hf : fits m B = true) :
    scores64 (m.map (Layer.map enc)) (x.map (C.map enc)) = scores m x := by
  unfold scores64 scores
  rw [← map_forward, List.map_map, List.map_map]
  apply List.map_congr_left
  intro z hz
  have hb := forward_bounded m B x hx z hz
  have m1 : (z.re * z.re).natAbs ≤ modelBound m B * modelBound m B := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hb.1 hb.1
  have m2 : (z.im * z.im).natAbs ≤ modelBound m B * modelBound m B := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hb.2 hb.2
  have hf' := of_decide_eq_true hf
  show (C.normSq (z.map enc)).toInt = C.normSq z
  rw [normSq_enc]
  apply toInt_enc
  show (z.re * z.re + z.im * z.im).natAbs < 2 ^ 63
  omega

/-- 主定理 2: 推論が返す答えは Z[i] 上の argmax であり、そのスコアは最大 -/
theorem infer_correct (m : Model Int) (n B : Nat) (x : List (C Int)) (k : Nat)
    (h : infer m n B x = some k) :
    k = argmax (scores m x) ∧ ∀ s ∈ scores m x, s ≤ (scores m x).getD k 0 := by
  unfold infer at h
  split at h
  next hc =>
    simp only [certified, Bool.and_eq_true] at hc
    obtain ⟨⟨_, ha⟩, hf⟩ := hc
    have hx : ∀ z ∈ x, Bounded B z :=
      fun z hz => of_decide_eq_true (List.all_eq_true.mp ha z hz)
    rw [scores_exact m B x hx hf] at h
    have hk := Option.some.inj h
    subst hk
    exact ⟨rfl, argmax_max _⟩
  next => cases h

/-- 主定理 3: 証明書を通る入力には必ず答える -/
theorem infer_answers (m : Model Int) (n B : Nat) (x : List (C Int))
    (h : certified m n B x = true) : (infer m n B x).isSome = true := by
  simp [infer, h]

end UHA.Infer
