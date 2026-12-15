module

public import MathRebase.GroupCodes.Congruence
public import Mathlib.Basic.Complex.Basic

/-!
# 同余矩阵的子式估计

若 A = N + mD，N 在复数域上的秩为 r，则 A 的任一 t 阶子式都被
m^(t-r) 整除。按行展开行列式，含多于 r 行 N 的项必为零。
另一方面，子式的绝对值不超过所选各行的绝对值之和的乘积。
这两个估计都无需假设 m 是素数。
-/

@[expose] public section

noncomputable section
open scoped Classical
open Matrix

namespace MathRebase.Minor

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem independent_rows (A : Matrix I J ℝ) (t : ℕ) (ht : A.rank = t) :
    ∃ r : Fin t → I, Function.Injective r ∧ LinearIndependent ℝ (A.row ∘ r) := by
  obtain ⟨K, r, hr, hs, hi⟩ := exists_linearIndependent' ℝ A.row
  let := Fintype.ofInjective r hr
  have hK : Fintype.card K = t := by
    rw [← ht, rank_eq_finrank_span_row, ← hs]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let e := (Fintype.equivFinOfCardEq hK).symm
  exact ⟨r ∘ e, hr.comp e.injective, hi.comp e e.injective⟩

/-- 按行和列各选一次基，得到阶数等于秩的非零整数子式。 -/
theorem exists_full_minor (A : Matrix I J ℤ) :
    let t := (A.map (Int.castRingHom ℝ)).rank
    ∃ (r : Fin t → I) (c : Fin t → J), Function.Injective r ∧ Function.Injective c ∧
      (A.submatrix r c).det ≠ 0 := by
  intro t
  let B := A.map (Int.castRingHom ℝ)
  obtain ⟨r, hr, hi⟩ := independent_rows B t rfl
  have hrow : LinearIndependent ℝ (B.submatrix r id).row := hi
  obtain ⟨c, hc, hj⟩ := independent_rows (B.submatrix r id)ᵀ t
    (by rw [rank_transpose, hrow.rank_matrix, Fintype.card_fin])
  have hcol : LinearIndependent ℝ (B.submatrix r c)ᵀ.row := hj
  have hn := ((isUnit_iff_isUnit_det _).mp
    (mulVec_surjective_iff_isUnit.mp hcol.mulVec_surjective)).ne_zero
  rw [det_transpose, ← RingHom.map_det_submatrix] at hn
  exact ⟨r, c, hr, hc, fun h => hn (by rw [h, map_zero])⟩

/-- 只需要各行的一范数上界。置换项求和不超过对所有函数求和。 -/
theorem det_le_rows [DecidableEq I] (A : Matrix I I ℤ) :
    A.det.natAbs ≤ ∏ i, ∑ j, (A i j).natAbs := by
  rw [← det_transpose, det_apply', Fintype.prod_sum (fun i j => (A i j).natAbs)]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine Finset.sum_le_sum_of_injOn (fun σ : Equiv.Perm I => (σ : I → I))
    (fun _ _ _ _ h => Equiv.ext (congrFun h)) (Finset.subset_univ _) ?_
    (fun _ _ _ => Nat.zero_le _)
  intro σ _
  simp only [Int.cast_id, Int.natAbs_mul, Int.natAbs_of_isUnit (Equiv.Perm.sign σ).isUnit,
    one_mul, Int.natAbs_prod, transpose_apply, le_refl]

variable [DecidableEq I]

private theorem det_mixed_eq_zero (N D : Matrix I I ℤ) (s : Finset I)
    (h : (N.map (Int.castRingHom ℂ)).rank < sᶜ.card) :
    (Matrix.of (s.piecewise D.row N.row)).det = 0 := by
  let B := Matrix.of (s.piecewise D.row N.row)
  let C := N.map (Int.castRingHom ℂ)
  by_contra hn
  have hd : (B.map (Int.castRingHom ℂ)).det ≠ 0 := by
    change ((Int.castRingHom ℂ).mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hn
  have hi := (linearIndependent_rows_of_det_ne_zero hd).comp
    (fun i : ↥sᶜ => i.val) Subtype.val_injective
  have he : (B.map (Int.castRingHom ℂ)).row ∘ (fun i : ↥sᶜ => i.val) =
      (C.submatrix (fun i : ↥sᶜ => i.val) id).row := by
    funext i j
    have hn' : i.val ∉ s := Finset.mem_compl.mp i.property
    simp [B, C, Finset.piecewise, hn']
  rw [he] at hi
  apply h.not_ge
  rw [← Fintype.card_coe, ← hi.rank_matrix]
  exact rank_submatrix_le _ _ _

/-- 对角化或消元可能改变模数，直接用多线性展开保留整除次数。 -/
theorem pow_dvd_det (N D : Matrix I I ℤ) (m : ℤ) :
    m ^ (Fintype.card I - (N.map (Int.castRingHom ℂ)).rank) ∣ (N + m • D).det := by
  let f := (detRowAlternating (n := I) (R := ℤ)).toMultilinearMap
  change _ ∣ f (N.row + fun i => m • D.row i)
  rw [add_comm, f.map_add_univ]
  apply Finset.dvd_sum
  intro s _
  let rows := s.piecewise D.row N.row
  have he : s.piecewise (fun i => m • D.row i) N.row =
      s.piecewise (fun i => m • rows i) rows := by
    funext i
    by_cases hi : i ∈ s <;> simp [rows, Finset.piecewise, hi]
  rw [he, f.map_piecewise_smul (fun _ => m) rows s]
  simp only [RingHom.id_apply, Finset.prod_const, smul_eq_mul]
  by_cases hs : (N.map (Int.castRingHom ℂ)).rank < sᶜ.card
  · have hz : f rows = 0 := det_mixed_eq_zero N D s hs
    rw [hz, mul_zero]
    exact dvd_zero _
  · rw [Finset.card_compl] at hs
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

omit [DecidableEq I] in
/-- 比较同一个非零子式的整除下界和绝对值上界。
每行的一范数至多为 2^a，模数为 2^q。 -/
theorem rank_bound (A N D : Matrix I J ℤ) (a q : ℕ)
    (he : A = N + (2 : ℤ) ^ q • D)
    (hb : ∀ i, ∑ j, (A i j).natAbs ≤ 2 ^ a) :
    let t := (A.map (Int.castRingHom ℝ)).rank
    q * (t - (N.map (Int.castRingHom ℂ)).rank) ≤ a * t := by
  intro t
  obtain ⟨r, c, _, hc, hn⟩ := exists_full_minor A
  have hdiv := pow_dvd_det (N.submatrix r c) (D.submatrix r c) ((2 : ℤ) ^ q)
  have hm : A.submatrix r c =
      N.submatrix r c + (2 : ℤ) ^ q • D.submatrix r c :=
    congrArg (fun X : Matrix I J ℤ => X.submatrix r c) he
  rw [← hm, Fintype.card_fin, ← submatrix_map] at hdiv
  have hlo := Int.natAbs_le_of_dvd_ne_zero hdiv hn
  simp only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] at hlo
  have hhi : (A.submatrix r c).det.natAbs ≤ (2 ^ a) ^ t := by
    refine (det_le_rows _).trans ?_
    have hc' (i : Fin t) : (∑ j, (A (r i) (c j)).natAbs) ≤ 2 ^ a := by
      rw [← Finset.sum_image (f := fun j => (A (r i) j).natAbs) hc.injOn]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (hb _)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, submatrix_apply] using
      Finset.prod_le_prod (s := Finset.univ) (fun i _ => hc' i)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul, pow_mul]
  exact le_trans (Nat.pow_le_pow_right (by positivity)
    (Nat.sub_le_sub_left (rank_submatrix_le _ r c) t)) (hlo.trans hhi)

end MathRebase.Minor
