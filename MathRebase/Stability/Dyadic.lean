module

public import MathRebase.Stability.Asymptotic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Positivity

/-!
# 带二进制分母的同余条件与单位矩阵归约

用整数分子 N 和 E 分别表示近似 Z = N / 2^b 和小误差 L = E / 2^b。
条件 T - Z - L 逐项属于 2^q ℤ，清分母后模数为 2^(b+q)。
联合观测单射时，可将切分归约到阶数等于精确切分秩的单位矩阵。
归约保持 b、q，也不放大相对误差。

单位矩阵的有限界和任意固定切分的推论见 `MathRebase.Stability.DyadicBound`。
-/

@[expose] public section

noncomputable section
open scoped Classical
universe u

namespace MathRebase.Dyadic

variable {A B : Type*}

def Matches (b q : ℕ) (T N E : Matrix A B ℤ) : Prop :=
  ∀ a c, N a c + E a c ≡ 2 ^ b * T a c [ZMOD (2 : ℤ) ^ (b + q)]

theorem matches_iff (b q : ℕ) (T N E : Matrix A B ℤ) :
    Matches b q T N E ↔ ∃ D : Matrix A B ℤ, ∀ a c,
      2 ^ b * T a c = N a c + E a c + 2 ^ b * (2 ^ q * D a c) := by
  unfold Matches
  simp only [Int.modEq_iff_dvd, pow_add, dvd_def, mul_assoc]
  constructor
  · intro h
    choose d hd using h
    exact ⟨Matrix.of d, fun a c => by rw [Matrix.of_apply, ← hd]; omega⟩
  · rintro ⟨D, h⟩ a c
    exact ⟨D a c, by rw [h]; omega⟩

variable [Fintype A] [Fintype B]

/-- mass 为精确指示矩阵的非零条目数。 -/
def relativeSquare (b mass : ℕ) (E : Matrix A B ℤ) : ℝ :=
  ((sqError E : ℝ) / mass) / ((2 : ℝ) ^ b) ^ 2

omit [Fintype A] in
/-- 特征零下，求秩时可以先清分母。 -/
theorem rank_unscale (b : ℕ) (N : Matrix A B ℤ) :
    (((2 : ℂ) ^ b)⁻¹ • N.map (Int.castRingHom ℂ)).rank =
      (N.map (Int.castRingHom ℂ)).rank := by
  apply Matrix.rank_smul_of_mem_nonZeroDivisors
  exact mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero))

variable {Ω : Type u} [AddGroup Ω] [Fintype Ω] [AddGroup A] [AddGroup B]
variable (f : Ω →+ A) (g : Ω →+ B)

/-- 选出误差不超过平均值的平移，同时保留同余和秩的单调性。 -/
theorem reduce_to_identity (hj : Function.Injective (f.prod g)) {b q : ℕ}
    (N E : Matrix A B ℤ) (h : Matches b q (Cut.matrix f g ℤ) N E) :
    ∃ U V : Matrix (Cut.Block f g) (Cut.Block f g) ℤ,
      Matches b q 1 U V ∧
      (U.map (Int.castRingHom ℂ)).rank ≤ (N.map (Int.castRingHom ℂ)).rank ∧
      relativeSquare b (Nat.card (Cut.Block f g)) V ≤ relativeSquare b (Nat.card Ω) E := by
  let row (d : Cut.Shift f g) := f ∘ Cut.shifted f g d
  let col (d : Cut.Shift f g) := g ∘ Cut.shifted f g d
  let err d := sqError (E.submatrix (row d) (col d))
  have hsum : (∑ d, Nat.card (Cut.Shift f g) * err d) ≤
      ∑ _ : Cut.Shift f g, sqError E := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (Cut.sum_sqError_le f g hj E)
  obtain ⟨d, _, hd⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨N.submatrix (row d) (col d), E.submatrix (row d) (col d), ?_, ?_, ?_⟩
  · rw [← Cut.shifted_minor f g d]
    exact fun i j => h (row d i) (col d j)
  · rw [← Matrix.submatrix_map]
    exact Matrix.rank_submatrix_le _ _ _
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos),
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    have hc : Nat.card (Cut.Shift f g) * Nat.card (Cut.Block f g) = Nat.card Ω :=
      (f.ker ⊔ g.ker).card_mul_index
    rw [← hc, ← mul_assoc, mul_comm _ (Nat.card (Cut.Shift f g))]
    exact Nat.mul_le_mul_right _ hd

end MathRebase.Dyadic
