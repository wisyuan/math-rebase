module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# 子群码的单次切分

一对群同态 `f, g` 描述两侧的观测，联合像就是码。允许输入有冗余，也允许某些
行或列从未出现。矩阵只记录一对观测值能否同时出现，不按原像的大小加权。

证明把非零行列按两个核之和的陪集配对。每个块选一个代表得到单位子矩阵，
再用同一组代表给出矩阵分解。这里的加法记号不要求群交换。
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace MathRebase.Cut

variable {Ω A B : Type*} [AddGroup Ω] [AddGroup A] [AddGroup B]
variable (f : Ω →+ A) (g : Ω →+ B)

/-- 同时可见的观测值形成矩阵的支撑。 -/
def compatible (a : A) (b : B) : Prop := ∃ x, f x = a ∧ g x = b

/-- 给定系数环的切分矩阵。域的选择与字母表的群结构彼此独立。 -/
def matrix (K : Type*) [Zero K] [One K] : Matrix A B K :=
  Matrix.of fun a b => if compatible f g a b then 1 else 0

/-- 非零块的指标。 -/
abbrev Block := Ω ⧸ (f.ker ⊔ g.ker)

def label : Ω →+ Block f g := QuotientAddGroup.mk' _

/-- 左右两侧的值能拼成一个码字，当且仅当它们的块标签相等。 -/
theorem compatible_iff (x y : Ω) :
    compatible f g (f x) (g y) ↔ label f g x = label f g y := by
  change _ ↔ (x : Ω ⧸ (f.ker ⊔ g.ker)) = (y : Ω ⧸ (f.ker ⊔ g.ker))
  rw [QuotientAddGroup.eq, AddSubgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨z, hx, hy⟩
    exact ⟨-x + z, by simp [AddMonoidHom.mem_ker, hx],
      -z + y, by simp [AddMonoidHom.mem_ker, hy], by simp [add_assoc]⟩
  · rintro ⟨a, ha, b, hb, h⟩
    rw [AddMonoidHom.mem_ker] at ha hb
    have hz : x + a + b = y := by rw [add_assoc, h, add_neg_cancel_left]
    exact ⟨x + a, by simp [ha], by rw [← hz, map_add g (x + a) b, hb, add_zero]⟩

def rep (i : Block f g) : Ω := Function.invFun (label f g) i

@[simp] theorem label_rep (i : Block f g) : label f g (rep f g i) = i :=
  Function.rightInverse_invFun (QuotientAddGroup.mk'_surjective (f.ker ⊔ g.ker)) i

variable (K : Type*) [Semiring K]

theorem matrix_apply_image (x y : Ω) :
    matrix f g K (f x) (g y) = if label f g x = label f g y then 1 else 0 := by
  simp only [matrix, Matrix.of_apply, compatible_iff]

/-- 从每个非零块取一行一列。 -/
theorem identity_minor [DecidableEq (Block f g)] :
    (matrix f g K).submatrix (f ∘ rep f g) (g ∘ rep f g) = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, Function.comp_apply, matrix_apply_image, label_rep,
    Matrix.one_apply]

/-- 代表行、列张成整个矩阵。不可达的观测值对应零行或零列。 -/
theorem factor [Fintype (Block f g)] :
    matrix f g K =
      (matrix f g K).submatrix id (g ∘ rep f g) *
      (matrix f g K).submatrix (f ∘ rep f g) id := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases ha : ∃ x, f x = a
  · obtain ⟨x, rfl⟩ := ha
    by_cases hb : ∃ y, g y = b
    · obtain ⟨y, rfl⟩ := hb
      simp [matrix_apply_image]
    · have hzero (a' : A) : matrix f g K a' b = 0 := by
        have hn : ¬ compatible f g a' b := fun ⟨y, _, h⟩ => hb ⟨y, h⟩
        simp [matrix, hn]
      simp [hzero]
  · have hzero (b' : B) : matrix f g K a b' = 0 := by
      have hn : ¬ compatible f g a b' := fun ⟨x, h, _⟩ => ha ⟨x, h⟩
      simp [matrix, hn]
    simp [hzero]

variable [Finite Ω] [Fintype B]

/-- 单切分的精确秩就是非零块数。 -/
theorem rank_eq_index (F : Type*) [Field F] :
    (matrix f g F).rank = (f.ker ⊔ g.ker).index := by
  let := Fintype.ofFinite (Block f g)
  change _ = Nat.card (Block f g)
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · rw [factor f g F]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · have h := (matrix f g F).rank_submatrix_le (f ∘ rep f g) (g ∘ rep f g)
    rwa [identity_minor, Matrix.rank_one] at h

/-- 不用除法的投影计数公式，保留联合像以处理非单射编码。 -/
theorem rank_mul_card (F : Type*) [Field F] :
    (matrix f g F).rank * Nat.card (f.prod g).range =
      Nat.card f.range * Nat.card g.range := by
  rw [rank_eq_index, ← AddSubgroup.index_ker, ← AddSubgroup.index_ker,
    ← AddSubgroup.index_ker, AddMonoidHom.ker_prod]
  have hi := AddSubgroup.relIndex_mul_index (show f.ker ⊓ g.ker ≤ f.ker from inf_le_left)
  have hs := AddSubgroup.relIndex_mul_index (show g.ker ≤ f.ker ⊔ g.ker from le_sup_right)
  rw [AddSubgroup.inf_relIndex_left] at hi
  rw [AddSubgroup.relIndex_sup_right] at hs
  rw [← hi, ← hs]
  ac_rfl

/-- 联合观测单射时，也可只数两个核的大小来求秩。 -/
theorem rank_mul_kernels (F : Type*) [Field F] (hj : Function.Injective (f.prod g)) :
    (matrix f g F).rank * (Nat.card f.ker * Nat.card g.ker) = Nat.card Ω := by
  have h := rank_mul_card f g F
  have hc : Nat.card (f.prod g).range = Nat.card Ω := Nat.card_range_of_injective hj
  rw [hc] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Ω))
  calc
    _ = (Nat.card f.ker * Nat.card g.ker) * ((matrix f g F).rank * Nat.card Ω) := by ac_rfl
    _ = (Nat.card f.ker * Nat.card f.range) * (Nat.card g.ker * Nat.card g.range) := by
      rw [h]
      ac_rfl
    _ = _ := by rw [AddSubgroup.card_ker_mul_card_range, AddSubgroup.card_ker_mul_card_range]

/-- 一侧保留全部输入时，秩正好是另一侧的输出个数。 -/
theorem rank_of_injective (F : Type*) [Field F] (hf : Function.Injective f) :
    (matrix f g F).rank = Nat.card g.range := by
  rw [rank_eq_index, f.ker_eq_bot hf, bot_sup_eq, AddSubgroup.index_ker]

end MathRebase.Cut
