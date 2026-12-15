module

public import MathRebase.GroupCodes.Cut
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# 均匀输入下的香农熵

先对任意有限输入上的函数定义熵。每个输入点的贡献是所见输出的自信息，
即该输出概率的倒数取二进制对数，再对输入取平均。这样不用对零概率取对数。
只有在证明了同态的非空纤维等大之后，才把熵化成像大小的对数。
-/

@[expose] public section

noncomputable section
namespace MathRebase

variable {Ω A B : Type*}

/-- 非空有限集上的均匀输入经过观测 `u` 后的熵，单位为比特。 -/
def entropy [Fintype Ω] [Nonempty Ω] (u : Ω → A) : ℝ :=
  (∑ x : Ω, Real.logb 2 ((Nat.card Ω : ℝ) / Nat.card {y : Ω // u y = u x})) /
    Nat.card Ω

/-- 两个观测共享同一次输入。 -/
def mutualInfo [Fintype Ω] [Nonempty Ω] (u : Ω → A) (v : Ω → B) : ℝ :=
  entropy u + entropy v - entropy (fun x => (u x, v x))

variable [AddGroup Ω] [AddGroup A] [AddGroup B]

/-- 每个非空纤维都是核的一次平移。 -/
theorem fiber_card (f : Ω →+ A) (x : Ω) :
    Nat.card {y : Ω // f y = f x} = Nat.card f.ker := by
  apply Nat.card_congr
  exact {
    toFun := fun y => ⟨-x + y.val, by simp [AddMonoidHom.mem_ker, y.property]⟩
    invFun := fun z => ⟨x + z.val, by
      simp [show f z.val = 0 from z.property]⟩
    left_inv := fun y => Subtype.ext (by simp)
    right_inv := fun z => Subtype.ext (by simp)
  }

variable [Fintype Ω]

/-- 对群同态，输出均匀分布在像上。 -/
theorem entropy_hom (f : Ω →+ A) :
    entropy f = Real.logb 2 (Nat.card f.range) := by
  have hk : (Nat.card f.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hΩ : (Nat.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h (x : Ω) : (Nat.card Ω : ℝ) / Nat.card {y : Ω // f y = f x} =
      Nat.card f.range := by
    rw [fiber_card, ← AddSubgroup.card_ker_mul_card_range f, Nat.cast_mul,
      mul_div_cancel_left₀ _ hk]
  unfold entropy
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_div_cancel_left₀ _ hΩ]

/-- 切分秩的二进制对数等于同一次均匀输入在两侧的互信息。 -/
theorem Cut.log_rank_eq_mutualInfo [Finite A] [Fintype B]
    (f : Ω →+ A) (g : Ω →+ B) (F : Type*) [Field F] :
    Real.logb 2 (Cut.matrix f g F).rank = mutualInfo f g := by
  have h := Cut.rank_mul_card f g F
  have hr : 0 < (Cut.matrix f g F).rank := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, zero_mul] at h
    exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne h
  change _ = entropy f + entropy g - entropy (f.prod g)
  rw [entropy_hom, entropy_hom, entropy_hom, eq_sub_iff_add_eq,
    ← Real.logb_mul (Nat.cast_ne_zero.mpr hr.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← Real.logb_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← Nat.cast_mul, ← Nat.cast_mul, h]

end MathRebase
