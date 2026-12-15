module

public import MathRebase.Stability.Integer
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# 标量矩阵的秩损失与平方误差

从 cI - E 的核取一组标准正交基。E 在这些基向量上相当于乘以 c。
将 Bessel 不等式逐行求和，每个丢失的维数至少耗费 c² 的平方误差。
-/

@[expose] public section

noncomputable section
open scoped Classical RealInnerProductSpace
open Matrix Module

namespace MathRebase.Frobenius

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- 实数矩阵上的估计，不需要 E 对称或可对角化。 -/
theorem nullity_le (c : ℝ) (E : Matrix I I ℝ) :
    ((Fintype.card I - (c • (1 : Matrix I I ℝ) - E).rank : ℕ) : ℝ) * c ^ 2 ≤
      ∑ i, ∑ j, E i j ^ 2 := by
  let A := c • (1 : Matrix I I ℝ) - E
  let e := WithLp.linearEquiv 2 ℝ (I → ℝ)
  let T := A.mulVecLin.comp e.toLinearMap
  let K := LinearMap.ker T
  let b := stdOrthonormalBasis ℝ K
  let v := K.subtypeₗᵢ ∘ b
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry _
  have hd : Fintype.card I - A.rank = finrank ℝ K := by
    have ht := T.finrank_range_add_finrank_ker
    have hr : LinearMap.range T = LinearMap.range A.mulVecLin :=
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)
    rw [hr, finrank_euclideanSpace] at ht
    change A.rank + finrank ℝ K = Fintype.card I at ht
    omega
  have he (k : Fin (finrank ℝ K)) : E *ᵥ (v k).ofLp = c • (v k).ofLp := by
    have hz : A *ᵥ (v k).ofLp = 0 := (b k).property
    rw [show A = c • (1 : Matrix I I ℝ) - E from rfl, sub_mulVec, smul_mulVec,
      one_mulVec, sub_eq_zero] at hz
    exact hz.symm
  have hrow (i : I) :
      ∑ k, ‖c * (v k).ofLp i‖ ^ 2 ≤ ∑ j, E i j ^ 2 := by
    let row : EuclideanSpace ℝ I := WithLp.toLp 2 (E i)
    have hval (k : Fin (finrank ℝ K)) : ⟪v k, row⟫ = c * (v k).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact congrFun (he k) i
    have hsum := hv.sum_inner_products_le (s := Finset.univ) row
    simp_rw [hval, EuclideanSpace.norm_sq_eq row] at hsum
    simpa only [Real.norm_eq_abs, sq_abs, row, WithLp.ofLp_toLp] using hsum
  rw [hd]
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hrow i))
  rw [Finset.sum_comm]
  have hk (k : Fin (finrank ℝ K)) : ∑ i, ‖c * (v k).ofLp i‖ ^ 2 = c ^ 2 := by
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq,
      hv.1 k, Real.norm_eq_abs, sq_abs, one_pow, mul_one]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

/-- 清分母后所有量都可以在自然数上比较。 -/
theorem rank_loss (c : ℕ) (E : Matrix I I ℤ) :
    (Fintype.card I -
      (((c : ℤ) • (1 : Matrix I I ℤ) - E).map (Int.castRingHom ℝ)).rank) * c ^ 2 ≤
      sqError E := by
  have he : ((c : ℤ) • (1 : Matrix I I ℤ) - E).map (Int.castRingHom ℝ) =
      (c : ℝ) • (1 : Matrix I I ℝ) - E.map (Int.castRingHom ℝ) := by
    ext i j
    change (((c : ℤ) * (1 : Matrix I I ℤ) i j - E i j : ℤ) : ℝ) =
      (c : ℝ) * (1 : Matrix I I ℝ) i j - (E i j : ℝ)
    simp [Matrix.one_apply, apply_ite]
  rw [he, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow]
  refine (nullity_le c _).trans_eq ?_
  simp only [sqError, Nat.cast_sum, Nat.cast_pow, Matrix.map_apply, Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]

end MathRebase.Frobenius
