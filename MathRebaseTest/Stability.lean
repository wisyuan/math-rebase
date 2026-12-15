module

import MathRebase

/-!
# 整数取等、分母精度、误差条件及零份张量
-/

open MathRebase
open scoped Classical

namespace Sharpness

-- T = diag(1,1), Z = diag(3,0), G = diag(-2,0), L = diag(0,1)。
-- 两个误差同时非零，相对秩损失和相对平方误差都恰为 1/2。
abbrev B := ZMod 2
abbrev f := AddMonoidHom.id B
def Z : Matrix B B ℤ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 3 else 0
def L : Matrix B B ℤ := Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0

example : (Z.map (Int.castRingHom ℂ)).rank = 1 ∧ sqError L = 1 := by
  have he : sqError L = 1 := by decide
  have ht : Cut.matrix f f ℤ = 1 := by
    ext i j
    simp [Cut.matrix, Cut.compatible, f, Matrix.one_apply]
  have hcong : ∀ i j, Z i j + L i j ≡ Cut.matrix f f ℤ i j [ZMOD 2] := by
    rw [ht]
    simp only [Int.ModEq]
    decide
  have hinj : Function.Injective (f.prod f) := fun _ _ h => congrArg Prod.fst h
  have hlo := Cut.rank_loss f f hinj ℂ (m := 2) (by decide) Z L hcong
  have hr : (Cut.matrix f f ℂ).rank = 2 := by
    rw [Cut.rank_of_injective _ _ _ (fun _ _ h => h), f.range_eq_top.mpr (fun x => ⟨x, rfl⟩),
      AddSubgroup.card_top, Nat.card_zmod]
  rw [Cut.sqError_matrix f f hinj, Nat.card_zmod, hr, he] at hlo
  have hhi : (Z.map (Int.castRingHom ℂ)).rank ≤ 1 := by
    let u : B → ℂ := fun i => if i = 0 then 3 else 0
    let v : B → ℂ := fun i => if i = 0 then 1 else 0
    have huv : Z.map (Int.castRingHom ℂ) = Matrix.vecMulVec u v := by
      ext i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [u, v, Z, Matrix.vecMulVec, hi, hj]
    rw [huv]
    exact Matrix.rank_vecMulVec_le _ _
  exact ⟨by omega, he⟩

end Sharpness

-- 分母为二且模二时，清分母后的同余必须在模四下检查。
example : ¬ Dyadic.Matches 1 1 (1 : Matrix Unit Unit ℤ) 0 0 := by
  intro h
  have hx := h () ()
  norm_num [Int.ModEq, Matrix.one_apply] at hx

example : Dyadic.Matches 1 1 (1 : Matrix Unit Unit ℤ) (-2) 0 := by
  rintro ⟨⟩ ⟨⟩
  norm_num [Int.ModEq, Matrix.one_apply, Matrix.ofNat_apply]

namespace Fractions

-- 目标 I，近似为 N/2，小误差为 E/2，整除误差为 diag(-16,0)。
-- 平方相对误差为 1/8，有限界给出相对秩损失至多 3/4。
private def N : Matrix Bool Bool ℤ := Matrix.of fun i j =>
  if i then (if j then 2 else -1) else (if j then 0 else 34)
private def E : Matrix Bool Bool ℤ := Matrix.of fun i j => if i && !j then 1 else 0

example : Dyadic.Matches 1 4 1 N E ∧ Dyadic.relativeSquare 1 2 E = 1 / 8 ∧
    Cut.relativeLoss 2 (((2 : ℂ) ^ 1)⁻¹ • N.map (Int.castRingHom ℂ)).rank ≤ 3 / 4 := by
  have hm : Dyadic.Matches 1 4 1 N E := by
    unfold Dyadic.Matches
    decide
  have hs : sqError E = 1 := by decide
  have he : Dyadic.relativeSquare 1 2 E = 1 / 8 := by norm_num [Dyadic.relativeSquare, hs]
  refine ⟨hm, he, ?_⟩
  have hb := Dyadic.identity_bound (by decide : 1 ≤ 4) N E hm
  rw [Nat.card_eq_fintype_card, Fintype.card_bool, he] at hb
  rw [Dyadic.rank_unscale]
  exact hb.trans (by norm_num)

-- 若不要求范数误差趋零，可把整个目标放进小误差项而让近似为零。
example : Dyadic.Matches 0 1 (1 : Matrix Unit Unit ℤ) 0 1 ∧
    Dyadic.relativeSquare 0 1 (1 : Matrix Unit Unit ℤ) = 1 ∧ Cut.relativeLoss 1 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Dyadic.Matches
    decide
  · have hs : sqError (1 : Matrix Unit Unit ℤ) = 1 := by decide
    norm_num [Dyadic.relativeSquare, hs]
  · norm_num [Cut.relativeLoss]

end Fractions

-- 零份时整张量只有一个条目。分母为二、无误差的提升在任意切分均保留秩。
example {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, AddGroup (G i)]
    [∀ i, Fintype (G i)] (C : AddSubgroup (∀ i, G i)) (S : Set ι) :
    Code.approxRank (G := G) (n := 0) S 1 (fun _ => 2) = 1 := by
  have hm : Code.matchesTensor C (n := 0) 1 4 (fun _ => 2) (fun _ => 0) := by
    intro x
    simp [Code.tensor]
  have h := Code.all_cuts_bound C (by decide : 1 ≤ 4) _ _ hm S
  have hz : Code.errorRatioSq C (n := 0) 1 (fun _ => 0) = 0 := by
    simp [Code.errorRatioSq, Code.square]
  rw [hz, pow_zero] at h
  apply le_antisymm
  · rw [Code.approxRank]
    exact (Matrix.rank_le_card_width _).trans (by simp [Code.Side])
  · by_contra! hl
    rw [Nat.lt_one_iff.mp hl] at h
    norm_num [Cut.relativeLoss] at h
