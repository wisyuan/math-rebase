module

public import MathRebase.GroupCodes.Copies
public import MathRebase.GroupCodes.Entropy
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.NormNum

/-!
# 从有限群直积中的子群到互信息下界

每个坐标可以有不同的字母表。任取坐标子集，两个投影合起来恰好保留全部码字。
以下三个定理分别对应计数、信息和纯同余稳定性，包含空切分与全切分。
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace MathRebase.Code

variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)]
variable (C : AddSubgroup (∀ i, G i)) (S : Set ι)

/-- 将码字限制到指定坐标。 -/
def proj : C →+ ((i : S) → G i.val) where
  toFun x i := x.val i.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem joint_injective : Function.Injective ((proj C S).prod (proj C Sᶜ)) := by
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ S
  · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
  · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩

/-- 将码的指示张量沿 S 和补集展开。 -/
abbrev flatten (R : Type*) [Zero R] [One R] := Cut.matrix (proj C S) (proj C Sᶜ) R

variable [Fintype ι] [∀ i, Fintype (G i)]

theorem rank_mul_card :
    (flatten C S ℂ).rank * Nat.card C =
      Nat.card (proj C S).range * Nat.card (proj C Sᶜ).range := by
  have h := Cut.rank_mul_card (proj C S) (proj C Sᶜ) ℂ
  have hj : Nat.card ((proj C S).prod (proj C Sᶜ)).range = Nat.card C :=
    Nat.card_range_of_injective (joint_injective C S)
  rwa [hj] at h

theorem log_rank_eq_mutualInfo :
    Real.logb 2 (flatten C S ℂ).rank = mutualInfo (proj C S) (proj C Sᶜ) :=
  Cut.log_rank_eq_mutualInfo _ _ ℂ

/-- 任意份、同一切分。只要求整数矩阵逐项与精确张量幂同余。 -/
theorem info_le_log_rank_of_modEq (n : ℕ) {m : ℕ} (hm : 1 < m)
    (Z : Matrix (Fin n → (i : S) → G i.val) (Fin n → (i : ↥(Sᶜ : Set ι)) → G i.val) ℤ)
    (h : ∀ a b, Z a b ≡ ∏ i, flatten C S ℤ (a i) (b i) [ZMOD (m : ℤ)]) :
    (n : ℝ) * mutualInfo (proj C S) (proj C Sᶜ) ≤
      Real.logb 2 (Z.map (Int.castRingHom ℂ)).rank := by
  have hp : 0 < (flatten C S ℂ).rank := by
    rw [flatten, Cut.rank_eq_index]
    exact Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hr := Cut.rank_pow_le_of_modEq (proj C S) (proj C Sᶜ) n ℂ hm Z h
  rw [← log_rank_eq_mutualInfo, ← Real.logb_pow, ← Nat.cast_pow]
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (pow_pos hp n))
    (Nat.cast_le.mpr hr)

end MathRebase.Code
