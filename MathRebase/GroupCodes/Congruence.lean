module

public import MathRebase.GroupCodes.Cut
public import Mathlib.Data.ZMod.Basic

/-!
# 整数近似的单切分秩界

只用整除约束，无范数误差。模数可以是合数，剩余环上只需计算行列式。
以下的秩始终在域上取，绝不把剩余环默认为域。
-/

@[expose] public section

namespace MathRebase

variable {A B I R : Type*} [Fintype B] [Fintype I] [DecidableEq I]
variable [CommRing R] [Nontrivial R]

/-- 整数矩阵在某个非平凡环中有单位子矩阵，则原子式在特征零的域中非零。 -/
theorem card_le_rank_of_identity_minor (F : Type*) [Field F] [CharZero F]
    (Z : Matrix A B ℤ) (row : I → A) (col : I → B)
    (h : (Z.map (Int.castRingHom R)).submatrix row col = 1) :
    Fintype.card I ≤ (Z.map (Int.castRingHom F)).rank := by
  have hn : (Z.submatrix row col).det ≠ 0 := by
    intro hz
    have he := (Int.castRingHom R).map_det_submatrix Z row col
    rw [hz, map_zero, h, Matrix.det_one] at he
    exact zero_ne_one he
  have hf : ((Z.map (Int.castRingHom F)).submatrix row col).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix]
    exact Int.cast_ne_zero.mpr hn
  rw [← Matrix.rank_of_det_ne_zero hf]
  exact Matrix.rank_submatrix_le _ _ _

namespace Cut

variable {Ω : Type*} [AddGroup Ω] [Finite Ω] [AddGroup A] [AddGroup B]
variable (f : Ω →+ A) (g : Ω →+ B)

/-- 一个码矩阵的任何整数提升都保留原切分的秩下界。 -/
theorem rank_le_of_lift (F : Type*) [Field F] [CharZero F] (Z : Matrix A B ℤ)
    (h : Z.map (Int.castRingHom R) = matrix f g R) :
    (matrix f g F).rank ≤ (Z.map (Int.castRingHom F)).rank := by
  classical
  let := Fintype.ofFinite (Block f g)
  rw [rank_eq_index]
  change Nat.card (Block f g) ≤ _
  rw [Nat.card_eq_fintype_card]
  apply card_le_rank_of_identity_minor (R := R) F Z (f ∘ rep f g) (g ∘ rep f g)
  rw [h, identity_minor]

/-- 单切分稳定性。只需逐项同余，模数不必随副本数增长。 -/
theorem rank_le_of_modEq (F : Type*) [Field F] [CharZero F] {m : ℕ} (hm : 1 < m)
    (Z : Matrix A B ℤ) (h : ∀ a b, Z a b ≡ matrix f g ℤ a b [ZMOD (m : ℤ)]) :
    (matrix f g F).rank ≤ (Z.map (Int.castRingHom F)).rank := by
  let : Fact (1 < m) := ⟨hm⟩
  apply rank_le_of_lift (R := ZMod m) f g F Z
  ext a b
  change (Z a b : ZMod m) = _
  rw [(ZMod.intCast_eq_intCast_iff _ _ m).mpr (h a b)]
  simp [matrix]

end Cut
end MathRebase
