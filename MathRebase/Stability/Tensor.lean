module

public import MathRebase.GroupCodes.Code
public import MathRebase.Stability.DyadicBound

/-!
# 同一近似张量的全部切分

N 和 E 各自只有一组条目，切分只改变条目的排列。每个切分的相对秩损失
都受同一上界控制。由此可以统一选择副本数的阈值。
这里没有假定几何谱值等于一般近似张量的切分秩积分。
-/

@[expose] public section

noncomputable section
open scoped Classical
open Filter Topology

namespace MathRebase.Code

variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)]
variable (C : AddSubgroup (∀ i, G i)) (S : Set ι) {n : ℕ}

/-- 每个副本的所有坐标。 -/
abbrev Input (G : ι → Type*) (n : ℕ) := Fin n → (i : ι) → G i

/-- 每个副本只保留一侧的坐标。 -/
abbrev Side (G : ι → Type*) (S : Set ι) (n : ℕ) := Fin n → (i : S) → G i.val

/-- 从完整条目到行列索引的双射。 -/
def splitInput (G : ι → Type*) (S : Set ι) (n : ℕ) :
    Input G n ≃ Side G S n × Side G Sᶜ n :=
  (Equiv.piCongrRight (fun _ : Fin n => Equiv.piEquivPiSubtypeProd (· ∈ S) G)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

/-- 码指示张量的 n 次幂。 -/
def tensor (n : ℕ) (x : Input G n) : ℤ :=
  ∏ k, if x k ∈ C then (1 : ℤ) else 0

/-- 对任意整数张量重排同一组系数。 -/
def unfoldAt (S : Set ι) (X : Input G n → ℤ) : Matrix (Side G S n) (Side G Sᶜ n) ℤ :=
  Matrix.of fun a b => X ((splitInput G S n).symm (a, b))

theorem unfold_tensor (n : ℕ) :
    unfoldAt S (tensor C n) =
      Cut.matrix (Cut.copies (proj C S) n) (Cut.copies (proj C Sᶜ) n) ℤ := by
  ext a b
  let x := (splitInput G S n).symm (a, b)
  have he : splitInput G S n x = (a, b) := Equiv.apply_symm_apply _ _
  rw [Cut.matrix_copies_apply]
  change (∏ k, if x k ∈ C then (1 : ℤ) else 0) = _
  apply Finset.prod_congr rfl
  intro k _
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) G
  have hx : e (x k) = (a k, b k) :=
    Prod.ext (congrFun (congrArg Prod.fst he) k) (congrFun (congrArg Prod.snd he) k)
  have hm : x k ∈ C ↔ Cut.compatible (proj C S) (proj C Sᶜ) (a k) (b k) := by
    constructor
    · intro h
      exact ⟨⟨x k, h⟩, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
    · rintro ⟨y, ha, hb⟩
      have hy : x k = y.val := e.injective (hx.trans (Prod.ext ha hb).symm)
      rw [hy]
      exact y.property
  simp only [Cut.matrix, Matrix.of_apply, hm]

variable [Fintype ι] [∀ i, Fintype (G i)]

def square (X : Input G n → ℤ) : ℕ := ∑ x, (X x).natAbs ^ 2

omit [∀ i, AddGroup (G i)] in
theorem square_unfold (X : Input G n → ℤ) : sqError (unfoldAt S X) = square X := by
  rw [sqError, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (splitInput G S n).symm (fun x => (X x).natAbs ^ 2)

theorem square_tensor (n : ℕ) : square (tensor C n) = Nat.card C ^ n := by
  suffices ∀ S : Set ι, sqError (unfoldAt S (tensor C n)) = Nat.card C ^ n from
    (square_unfold ∅ _).symm.trans (this ∅)
  intro S
  rw [unfold_tensor, Cut.sqError_matrix _ _
    (Cut.joint_injective_copies _ _ (joint_injective C S) n), Nat.card_fun, Nat.card_fin]

/-- 分母为 2^b 时的相对 Frobenius 误差平方。 -/
def errorRatioSq (b : ℕ) (E : Input G n → ℤ) : ℝ :=
  ((square E : ℝ) / square (tensor C n)) / ((2 : ℝ) ^ b) ^ 2

/-- 实际近似张量沿 S 展开后的复秩。 -/
def approxRank (S : Set ι) (b : ℕ) (N : Input G n → ℤ) : ℕ :=
  (((2 : ℂ) ^ b)⁻¹ • (unfoldAt S N).map (Int.castRingHom ℂ)).rank

/-- 一次给出 N 和 E 的所有条目。整除误差可以任意大。 -/
def matchesTensor (b q : ℕ) (N E : Input G n → ℤ) : Prop :=
  ∀ x, N x + E x ≡ 2 ^ b * tensor C n x [ZMOD (2 : ℤ) ^ (b + q)]

/-- 同一个张量，所有切分使用完全相同的误差界。 -/
theorem all_cuts_bound {b q : ℕ} (hq : 1 ≤ q) (N E : Input G n → ℤ)
    (h : matchesTensor C b q N E) :
    ∀ S : Set ι, Cut.relativeLoss ((flatten C S ℂ).rank ^ n) (approxRank S b N) ≤
      2 * errorRatioSq C b E + 2 * ((b : ℝ) / q) := by
  intro S
  have hm : Dyadic.Matches b q (unfoldAt S (tensor C n)) (unfoldAt S N) (unfoldAt S E) :=
    fun a d => h ((splitInput G S n).symm (a, d))
  rw [unfold_tensor] at hm
  have hb := Dyadic.cut_bound _ _ (Cut.joint_injective_copies _ _ (joint_injective C S) n)
    hq _ _ hm
  rw [approxRank, Dyadic.rank_unscale, errorRatioSq, square_tensor]
  simpa only [Cut.rank_copies, Dyadic.relativeSquare, square_unfold, Nat.card_fun,
    Nat.card_fin, flatten] using hb

private theorem log_lower {t r : ℕ} (ht : 0 < t) (h : Cut.relativeLoss t r < 1 / 2) :
    Real.logb 2 t ≤ Real.logb 2 r + 1 := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [Cut.relativeLoss, div_lt_iff₀ ht'] at h
  have ha : 2 * (t - r) < t := by
    have hl : 2 * ((t - r : ℕ) : ℝ) < (t : ℝ) := by linarith
    exact_mod_cast hl
  have hr : 0 < r := by omega
  have he : (t : ℝ) ≤ (r : ℝ) * 2 := by exact_mod_cast (show t ≤ r * 2 by omega)
  have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht' he
  rwa [Real.logb_mul (Nat.cast_ne_zero.mpr hr.ne') two_ne_zero,
    Real.logb_self_eq_one (by norm_num)] at hb

/-- 副本数充分大时，所有切分的对数秩都至少为 n 倍互信息减去 1 比特。
阈值只取决于两类误差。 -/
theorem all_cuts_eventually (b q : ℕ → ℕ) (N E : ∀ n, Input G n → ℤ)
    (hq : ∀ n, 1 ≤ q n) (h : ∀ n, matchesTensor C (b n) (q n) (N n) (E n))
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (he : Tendsto (fun n => errorRatioSq C (b n) (E n)) atTop (𝓝 0)) :
    ∀ᶠ (n : ℕ) in atTop, ∀ S : Set ι, (n : ℝ) * mutualInfo (proj C S) (proj C Sᶜ) ≤
      Real.logb 2 (approxRank S (b n) (N n)) + 1 := by
  have ht := (he.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  intro S
  have hp : 0 < (flatten C S ℂ).rank := by
    rw [flatten, Cut.rank_eq_index]
    exact Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  rw [← log_rank_eq_mutualInfo, ← Real.logb_pow, ← Nat.cast_pow]
  exact log_lower (pow_pos hp n) ((all_cuts_bound C (hq n) _ _ (h n) S).trans_lt hn)

end MathRebase.Code
