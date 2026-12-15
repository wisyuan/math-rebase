module

public import MathRebase.Stability.Dyadic
public import MathRebase.Stability.Minor
public import MathRebase.Stability.Frobenius

/-!
# 带二进制分母的双误差界

设 c = 2^b。将平方误差大于 c²/2 的行置零，至多把平方误差翻倍。
保留下来的行中，整数误差的一范数不超过其平方和。因此 cI 减去误差后，
每行的一范数至多为 c²。将子式的上下界用于同一个矩阵，就能同时控制两类损失。

下面给出的有限界对任意阶数成立，无需假设 q 随副本数增长。
-/

@[expose] public section

noncomputable section
open scoped Classical
open Matrix Filter Topology
universe u

namespace MathRebase.Dyadic

variable {I : Type u} [Fintype I] [DecidableEq I]

private def keep (c : ℕ) (E : Matrix I I ℤ) (i : I) : Prop :=
  2 * ∑ j, (E i j).natAbs ^ 2 ≤ c ^ 2

private def masked (c : ℕ) (E X : Matrix I I ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j => if keep c E i then X i j else 0

private def adjusted (c : ℕ) (E : Matrix I I ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j => if keep c E i then E i j else (c : ℤ) * (1 : Matrix I I ℤ) i j

private theorem error_adjusted (c : ℕ) (E : Matrix I I ℤ) :
    sqError (adjusted c E) ≤ 2 * sqError E := by
  rw [sqError, sqError, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : keep c E i
  · simp only [adjusted, of_apply, ite_eq_left h]
    omega
  · have ht := le_of_not_ge (show ¬ 2 * ∑ j, (E i j).natAbs ^ 2 ≤ c ^ 2 from h)
    rw [Finset.sum_eq_single i]
    · simpa [adjusted, h] using ht
    · intro j _ hj
      simp [adjusted, h, Matrix.one_apply, Ne.symm hj]
    · simp

private theorem rank_masked (c : ℕ) (E N : Matrix I I ℤ) :
    ((masked c E N).map (Int.castRingHom ℂ)).rank ≤ (N.map (Int.castRingHom ℂ)).rank := by
  let P : Matrix I I ℂ := diagonal (fun i => if keep c E i then 1 else 0)
  have hm : (masked c E N).map (Int.castRingHom ℂ) = P * N.map (Int.castRingHom ℂ) := by
    ext i j
    by_cases hi : keep c E i <;> simp [P, diagonal_mul, masked, hi]
  rw [hm]
  exact rank_mul_le_right _ _

private theorem row_adjusted (c : ℕ) (E : Matrix I I ℤ) (i : I) :
    ∑ j, (((c : ℤ) • (1 : Matrix I I ℤ) - adjusted c E) i j).natAbs ≤ c ^ 2 := by
  change ∑ j, ((c : ℤ) * (1 : Matrix I I ℤ) i j - adjusted c E i j).natAbs ≤ _
  by_cases h : keep c E i
  · have h1 : (∑ j, (E i j).natAbs) ≤ ∑ j, (E i j).natAbs ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.le_self_pow (by decide) _
    simp only [adjusted, of_apply, ite_eq_left h]
    refine (Finset.sum_le_sum (fun j _ => Int.natAbs_sub_le _ (E i j))).trans ?_
    rw [Finset.sum_add_distrib]
    have he : ∑ j, ((c : ℤ) * (1 : Matrix I I ℤ) i j).natAbs = c := by
      simp [Matrix.one_apply, apply_ite]
    rw [he]
    unfold keep at h
    by_cases hc : c ≤ 1
    · have heq : c ^ 2 = c := by interval_cases c <;> decide
      omega
    · have ha : 2 * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      omega
  · simp [adjusted, h]

private theorem aligned {b q : ℕ} {N E : Matrix I I ℤ}
    (h : Matches b q 1 N E) :
    ∃ D : Matrix I I ℤ, ((2 ^ b : ℕ) : ℤ) • (1 : Matrix I I ℤ) - adjusted (2 ^ b) E =
      masked (2 ^ b) E N + (2 : ℤ) ^ (b + q) • D := by
  obtain ⟨D, hd⟩ := (matches_iff _ _ _ _ _).mp h
  refine ⟨masked (2 ^ b) E D, ?_⟩
  ext i j
  change ((2 ^ b : ℕ) : ℤ) * (1 : Matrix I I ℤ) i j - adjusted (2 ^ b) E i j =
    masked (2 ^ b) E N i j + (2 : ℤ) ^ (b + q) * masked (2 ^ b) E D i j
  by_cases hi : keep (2 ^ b) E i
  · simp only [adjusted, masked, of_apply, ite_eq_left hi, Nat.cast_pow, Nat.cast_ofNat, hd i j,
      pow_add, mul_assoc]
    omega
  · simp [adjusted, masked, hi]

private theorem add_losses (n t r e b q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (h₁ : (n - t) * (2 ^ b) ^ 2 ≤ 2 * e)
    (h₂ : q * (t - r) ≤ 2 * b * n) :
    Cut.relativeLoss n r ≤ 2 * ((e : ℝ) / n / ((2 : ℝ) ^ b) ^ 2) + 2 * ((b : ℝ) / q) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ha : ((n - t : ℕ) : ℝ) / n ≤ 2 * ((e : ℝ) / n / ((2 : ℝ) ^ b) ^ 2) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_right_comm _ (n : ℝ)]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast h₁
  have hb : ((t - r : ℕ) : ℝ) / n ≤ 2 * ((b : ℝ) / q) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hn' hq', mul_comm _ (q : ℝ)]
    exact_mod_cast h₂
  refine le_trans ?_ (add_le_add ha hb)
  rw [Cut.relativeLoss, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn'.le

/-- 有限阶单位矩阵的显式估计。两项分别来自平方误差和二进制分母。 -/
theorem identity_bound [Nonempty I] {b q : ℕ} (hq : 1 ≤ q)
    (N E : Matrix I I ℤ) (h : Matches b q 1 N E) :
    Cut.relativeLoss (Nat.card I) (N.map (Int.castRingHom ℂ)).rank ≤
      2 * relativeSquare b (Nat.card I) E + 2 * ((b : ℝ) / q) := by
  let c := (2 : ℕ) ^ b
  let A := (c : ℤ) • (1 : Matrix I I ℤ) - adjusted c E
  let t := (A.map (Int.castRingHom ℝ)).rank
  have ht : t ≤ Fintype.card I := rank_le_card_width _
  obtain ⟨D, hd⟩ := aligned h
  have hrows (i : I) : ∑ j, (A i j).natAbs ≤ 2 ^ (2 * b) := by
    rw [mul_comm 2 b, pow_mul]
    exact row_adjusted c E i
  have hm := Minor.rank_bound A (masked c E N) D (2 * b) (b + q) hd hrows
  rw [Nat.card_eq_fintype_card]
  apply add_losses _ t _ _ _ _ Fintype.card_pos hq
  · exact (Frobenius.rank_loss c (adjusted c E)).trans (error_adjusted c E)
  · exact (Nat.mul_le_mul (Nat.le_add_left q b)
      (Nat.sub_le_sub_left (rank_masked c E N) t)).trans
      (hm.trans (Nat.mul_le_mul_left _ ht))

variable {Ω A B : Type*} [AddGroup Ω] [Fintype Ω] [AddGroup A] [Fintype A]
  [AddGroup B] [Fintype B] (f : Ω →+ A) (g : Ω →+ B)

/-- 任意固定切分。两侧的观测合起来能识别每个输入。 -/
theorem cut_bound (hj : Function.Injective (f.prod g)) {b q : ℕ} (hq : 1 ≤ q)
    (N E : Matrix A B ℤ) (h : Matches b q (Cut.matrix f g ℤ) N E) :
    Cut.relativeLoss (Cut.matrix f g ℂ).rank (N.map (Int.castRingHom ℂ)).rank ≤
      2 * relativeSquare b (Nat.card Ω) E + 2 * ((b : ℝ) / q) := by
  obtain ⟨U, V, hu, hr, hv⟩ := reduce_to_identity f g hj N E h
  have he : (Cut.matrix f g ℂ).rank = Nat.card (Cut.Block f g) := Cut.rank_eq_index f g ℂ
  rw [he]
  refine le_trans ?_ ((identity_bound hq U V hu).trans ?_)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hr _))
      (Nat.cast_nonneg _)
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hv (by norm_num)) _

/-- 允许跨副本相关的近似。分母位数与同余精度之比、相对平方误差都趋于零时，
每个固定切分的相对秩损失也趋于零。 -/
theorem loss_tendsto_zero (hj : Function.Injective (f.prod g)) (b q : ℕ → ℕ)
    (N E : ∀ n : ℕ, Matrix (Fin n → A) (Fin n → B) ℤ)
    (hq : ∀ n, 1 ≤ q n)
    (h : ∀ n, Matches (b n) (q n)
      (Cut.matrix (Cut.copies f n) (Cut.copies g n) ℤ) (N n) (E n))
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (he : Tendsto (fun n => relativeSquare (b n) (Nat.card Ω ^ n) (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => Cut.relativeLoss ((Cut.matrix f g ℂ).rank ^ n)
      ((N n).map (Int.castRingHom ℂ)).rank) atTop (𝓝 0) := by
  have ht := (he.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ ht
  intro n
  simpa only [Cut.rank_copies, Nat.card_fun, Nat.card_fin] using
    cut_bound _ _ (Cut.joint_injective_copies f g hj n) (hq n) (N n) (E n) (h n)

end MathRebase.Dyadic
