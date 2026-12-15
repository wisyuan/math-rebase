module

public import MathRebase.GroupCodes.Congruence

/-!
# 整数系数下的双误差单切分界

假设 Z 和 L 都是整数矩阵，目标矩阵 T 满足 T = Z + G + L，其中 G 的每项都被
m 整除。等价地，Z + L 逐项与 T 模 m 同余。这里 m ≥ 2，G 没有范数限制。

对每个单位子矩阵，删去 L 有非零项的行，并删去同编号的列。剩余主子矩阵
在模 m 下仍为单位阵。整数的非零项至少贡献一个单位的平方误差。对一族
互不重叠的单位子矩阵求和，得到整个切分的相对秩损失界。
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace MathRebase

variable {A B I : Type*}

/-- 整数矩阵的 Frobenius 范数平方，用自然数精确表示。 -/
def sqError [Fintype A] [Fintype B] (L : Matrix A B ℤ) : ℕ :=
  ∑ a, ∑ b, (L a b).natAbs ^ 2

/-- 对一个单位子矩阵，发生秩损失的行数由该子矩阵上的平方误差控制。 -/
theorem minor_rank_loss [Fintype B] [Fintype I] [DecidableEq I]
    (F : Type*) [Field F] [CharZero F] {m : ℕ} (hm : 1 < m)
    (T Z L : Matrix A B ℤ) (h : ∀ a b, Z a b + L a b ≡ T a b [ZMOD (m : ℤ)])
    (row : I → A) (col : I → B) (ht : T.submatrix row col = 1) :
    Fintype.card I ≤ (Z.map (Int.castRingHom F)).rank + sqError (L.submatrix row col) := by
  let : Fact (1 < m) := ⟨hm⟩
  let good (i : I) := ∀ j, L (row i) (col j) = 0
  have hg : Fintype.card {i // good i} ≤ (Z.map (Int.castRingHom F)).rank := by
    apply card_le_rank_of_identity_minor (R := ZMod m) F Z
      (fun i : {i // good i} => row i.val) (fun i => col i.val)
    ext i j
    have hij := h (row i.val) (col j.val)
    rw [i.property j.val, add_zero] at hij
    change (Z (row i.val) (col j.val) : ZMod m) = _
    rw [(ZMod.intCast_eq_intCast_iff _ _ m).mpr hij]
    change ((T.submatrix row col i.val j.val : ℤ) : ZMod m) = _
    rw [ht]
    simp [Matrix.one_apply, Subtype.ext_iff]
  have hb : Fintype.card {i // ¬ good i} ≤ sqError (L.submatrix row col) := by
    rw [Fintype.card_subtype, Finset.card_filter, sqError]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : good i
    · simp [hi]
    · rw [ite_eq_left hi]
      obtain ⟨j, hj⟩ := not_forall.mp hi
      exact le_trans (show 1 ≤ (L (row i) (col j)).natAbs ^ 2 from
        pow_pos (Int.natAbs_pos.mpr hj) _) (Finset.single_le_sum
          (f := fun v => (L (row i) (col v)).natAbs ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [Fintype.card_subtype_compl] at hb
  omega

namespace Cut

variable {Ω : Type*} [AddGroup Ω] [AddGroup A] [AddGroup B]
variable (f : Ω →+ A) (g : Ω →+ B)

/-- 保持块标签不变的一切平移。 -/
abbrev Shift := ↥(f.ker ⊔ g.ker)

def shifted (d : Shift f g) (i : Block f g) := rep f g i + d.val

@[simp] theorem label_shifted (d : Shift f g) (i : Block f g) :
    label f g (shifted f g d i) = i := by
  have hd : d.val ∈ (label f g).ker := by
    rw [label, QuotientAddGroup.ker_mk']
    exact d.property
  rw [shifted, map_add, label_rep, AddMonoidHom.mem_ker.mp hd, add_zero]

theorem shifted_minor [DecidableEq (Block f g)] (d : Shift f g) :
    (matrix f g ℤ).submatrix (f ∘ shifted f g d) (g ∘ shifted f g d) = 1 := by
  ext i j
  simp [matrix_apply_image, Matrix.one_apply]

/-- 由平移和两个块标签指定一个矩阵条目。 -/
def cell (p : Shift f g × Block f g × Block f g) : A × B :=
  (f (shifted f g p.1 p.2.1), g (shifted f g p.1 p.2.2))

/-- 两侧合起来能恢复输入时，不同平移得到的子矩阵连零条目也不重叠。 -/
theorem cell_injective (hj : Function.Injective (f.prod g)) :
    Function.Injective (cell f g) := by
  rintro ⟨d, i, j⟩ ⟨d', i', j'⟩ h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  have hi : i = i' := by
    have he := (compatible_iff f g (shifted f g d i) (shifted f g d' i')).mp
      ⟨shifted f g d' i', ha.symm, rfl⟩
    simpa using he
  have hk : j = j' := by
    have he := (compatible_iff f g (shifted f g d j) (shifted f g d' j')).mp
      ⟨shifted f g d j, rfl, hb⟩
    simpa using he
  subst i' j'
  simp only [shifted, map_add, add_right_inj] at ha hb
  have hd : d = d' := Subtype.ext (hj (Prod.ext ha hb))
  rw [hd]

variable [Fintype Ω] [Fintype A] [Fintype B]

theorem sqError_matrix (hj : Function.Injective (f.prod g)) :
    sqError (matrix f g ℤ) = Nat.card Ω := by
  have hs : Finset.univ.filter (fun p : A × B => compatible f g p.1 p.2) =
      Finset.univ.image (f.prod g) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_image]
    simp [compatible, Prod.ext_iff]
  have he (a : A) (b : B) : (matrix f g ℤ a b).natAbs ^ 2 =
      if compatible f g a b then 1 else 0 := by
    simp only [matrix, Matrix.of_apply]
    split <;> decide
  unfold sqError
  simp_rw [he]
  rw [← Fintype.sum_prod_type', Finset.sum_boole, hs, Finset.card_image_of_injective _ hj,
    Finset.card_univ, Nat.cast_id, Nat.card_eq_fintype_card]

/-- 逐个子矩阵计算平方误差再相加，不会重复计入任何条目。 -/
theorem sum_sqError_le (hj : Function.Injective (f.prod g)) (L : Matrix A B ℤ) :
    (∑ d : Shift f g,
      sqError (L.submatrix (f ∘ shifted f g d) (g ∘ shifted f g d))) ≤ sqError L := by
  let e (p : A × B) := (L p.1 p.2).natAbs ^ 2
  have h : ∑ p, e (cell f g p) ≤ ∑ p, e p := by
    rw [← Finset.sum_image (cell_injective f g hj).injOn]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simpa only [Fintype.sum_prod_type, e, cell, sqError, Matrix.submatrix_apply,
    Function.comp_apply] using h

/-- 子矩阵求和后的整数界。平移数乘以单个子矩阵的阶数就是码字数。 -/
theorem card_le_rank_add_error (hj : Function.Injective (f.prod g))
    (F : Type*) [Field F] [CharZero F] {m : ℕ} (hm : 1 < m)
    (Z L : Matrix A B ℤ)
    (h : ∀ a b, Z a b + L a b ≡ matrix f g ℤ a b [ZMOD (m : ℤ)]) :
    Nat.card Ω ≤ Nat.card (Shift f g) * (Z.map (Int.castRingHom F)).rank + sqError L := by
  have hb := Finset.sum_le_sum (s := Finset.univ) fun (d : Shift f g) _ =>
    minor_rank_loss F hm (matrix f g ℤ) Z L h _ _ (shifted_minor f g d)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card] at hb
  have hc : Nat.card (Shift f g) * Nat.card (Block f g) = Nat.card Ω :=
    (f.ker ⊔ g.ker).card_mul_index
  rw [hc] at hb
  exact hb.trans (Nat.add_le_add_left (sum_sqError_le f g hj L) _)

/-- 纯整数版本的双误差界。秩的相对损失不超过相对 Frobenius 误差的平方。
使用自然数截断减法，秩不降时左端为零。 -/
theorem rank_loss (hj : Function.Injective (f.prod g))
    (F : Type*) [Field F] [CharZero F] {m : ℕ} (hm : 1 < m)
    (Z L : Matrix A B ℤ)
    (h : ∀ a b, Z a b + L a b ≡ matrix f g ℤ a b [ZMOD (m : ℤ)]) :
    sqError (matrix f g ℤ) * ((matrix f g F).rank - (Z.map (Int.castRingHom F)).rank) ≤
      sqError L * (matrix f g F).rank := by
  have hb := Nat.mul_le_mul_right (f.ker ⊔ g.ker).index
    (card_le_rank_add_error f g hj F hm Z L h)
  rw [Nat.add_mul, mul_right_comm (Nat.card (Shift f g)),
    show Nat.card (Shift f g) * (f.ker ⊔ g.ker).index = Nat.card Ω from
      (f.ker ⊔ g.ker).card_mul_index] at hb
  rw [sqError_matrix f g hj, rank_eq_index, Nat.mul_sub, Nat.sub_le_iff_le_add, add_comm]
  exact hb

end Cut
end MathRebase
