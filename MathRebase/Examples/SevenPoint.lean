module

public import MathRebase.GroupCodes.Entropy
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

/-!
# 七点码的 4 对 3 切分

左侧保留 a、b、c 和三者之和，右侧保留三个两两之和。
先对任意有限交换群求出秩和互信息，再专门化到两个四阶群。
-/

@[expose] public section

noncomputable section
namespace MathRebase.SevenPoint

variable (G : Type*) [AddCommGroup G]

abbrev Input := G × G × G

def left : Input G →+ (Input G × G) where
  toFun p := (p, p.1 + p.2.1 + p.2.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨trivial, by abel⟩

def right : Input G →+ Input G where
  toFun p := (p.1 + p.2.1, p.1 + p.2.2, p.2.1 + p.2.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩

abbrev twice : G →+ G := nsmulAddMonoidHom 2

/-- 右侧的核恰好由 (a, -a, -a) 构成，其中 2a = 0。 -/
theorem mem_ker_right (x : Input G) :
    x ∈ (right G).ker ↔ x.2.1 = -x.1 ∧ x.2.2 = -x.1 ∧ x.1 ∈ (twice G).ker := by
  obtain ⟨a, b, c⟩ := x
  change (a + b, a + c, b + c) = (0, 0, 0) ↔
    b = -a ∧ c = -a ∧ (2 : ℕ) • a = 0
  rw [Prod.mk.injEq, Prod.mk.injEq, two_smul]
  constructor
  · rintro ⟨hb, hc, hbc⟩
    have h₁ := eq_neg_of_add_eq_zero_right hb
    have h₂ := eq_neg_of_add_eq_zero_right hc
    refine ⟨h₁, h₂, ?_⟩
    rw [h₁, h₂, ← neg_add, neg_eq_zero] at hbc
    exact hbc
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨add_neg_cancel _, add_neg_cancel _, by rw [← neg_add, h, neg_zero]⟩

def kerEquiv : (right G).ker ≃ (twice G).ker where
  toFun x := ⟨x.val.1, ((mem_ker_right G _).mp x.property).2.2⟩
  invFun a := ⟨(a.val, -a.val, -a.val), (mem_ker_right G _).mpr ⟨rfl, rfl, a.property⟩⟩
  left_inv x := by
    obtain ⟨hb, hc, _⟩ := (mem_ker_right G _).mp x.property
    exact Subtype.ext (Prod.ext rfl (Prod.ext hb.symm hc.symm))
  right_inv _ := rfl

variable [Fintype G]

/-- 右侧可见的不同三元组数等于两份自由输入再乘以加倍映射的像大小。 -/
theorem rank :
    (Cut.matrix (left G) (right G) ℂ).rank =
      Nat.card G ^ 2 * Nat.card (twice G).range := by
  rw [Cut.rank_of_injective _ _ _ (fun _ _ h => congrArg Prod.fst h)]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (right G).ker))
  rw [AddSubgroup.card_ker_mul_card_range, Nat.card_congr (kerEquiv G),
    mul_left_comm, AddSubgroup.card_ker_mul_card_range]
  simp only [Input, Nat.card_prod, pow_two, mul_assoc]

/-- 互信息的变化完全由同一个元素加倍后的熵决定。 -/
theorem info :
    mutualInfo (left G) (right G) =
      2 * Real.logb 2 (Nat.card G) + entropy (twice G) := by
  rw [← Cut.log_rank_eq_mutualInfo _ _ ℂ, rank, entropy_hom, Nat.cast_mul, Nat.cast_pow,
    Real.logb_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Real.logb_pow]
  norm_num

abbrev Klein := ZMod 2 × ZMod 2

theorem rank_cyclic : (Cut.matrix (left (ZMod 4)) (right (ZMod 4)) ℂ).rank = 32 := by
  rw [rank, twice, IsAddCyclic.card_nsmulAddMonoidHom_range, Nat.card_zmod]
  decide

theorem rank_klein : (Cut.matrix (left Klein) (right Klein) ℂ).rank = 16 := by
  have h : (twice Klein).ker = ⊤ := by
    apply top_unique
    have ht : ∀ x : Klein, (2 : ℕ) • x = 0 := by decide
    exact fun x _ => ht x
  rw [rank, ← AddSubgroup.index_ker, h, AddSubgroup.index_top, Nat.card_prod, Nat.card_zmod]
  decide

theorem bits_cyclic : mutualInfo (left (ZMod 4)) (right (ZMod 4)) = 5 := by
  rw [← Cut.log_rank_eq_mutualInfo _ _ ℂ, rank_cyclic,
    show ((32 : ℕ) : ℝ) = 2 ^ 5 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem bits_klein : mutualInfo (left Klein) (right Klein) = 4 := by
  rw [← Cut.log_rank_eq_mutualInfo _ _ ℂ, rank_klein,
    show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

end MathRebase.SevenPoint
