module

public import MathRebase.GroupCodes.Congruence
public import Mathlib.Data.Fintype.Pi

/-!
# 独立副本与整系数近似

先把同一侧的坐标按副本合并，再逐项比较矩阵与乘积公式。结论允许任意
整数近似矩阵，不要求近似本身能分解为副本的乘积。空乘积也包含在内。
-/

@[expose] public section

noncomputable section
namespace MathRebase.Cut

variable {Ω A B : Type*} [AddGroup Ω] [AddGroup A] [AddGroup B]
variable (f : Ω →+ A) (g : Ω →+ B) (n : ℕ)

/-- 每份输入各自接受同一观测。 -/
def copies : (Fin n → Ω) →+ (Fin n → A) where
  toFun x i := f (x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem compatible_copies (a : Fin n → A) (b : Fin n → B) :
    compatible (copies f n) (copies g n) a b ↔ ∀ i, compatible f g (a i) (b i) := by
  constructor
  · rintro ⟨x, rfl, rfl⟩ i
    exact ⟨x i, rfl, rfl⟩
  · intro h
    unfold compatible at h
    choose x hx hy using h
    exact ⟨x, funext hx, funext hy⟩

/-- 合并两侧后，这就是原矩阵的张量幂。 -/
theorem matrix_copies_apply (R : Type*) [CommRing R] (a : Fin n → A) (b : Fin n → B) :
    matrix (copies f n) (copies g n) R a b =
      ∏ i, matrix f g R (a i) (b i) := by
  classical
  simp only [matrix, Matrix.of_apply, compatible_copies]
  by_cases h : ∀ i, compatible f g (a i) (b i)
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem card_range_copies :
    Nat.card (copies f n).range = Nat.card f.range ^ n := by
  let e : (copies f n).range ≃ (Fin n → f.range) := {
    toFun := fun a i => ⟨a.val i, by
      obtain ⟨x, hx⟩ := a.property
      exact ⟨x i, congrFun hx i⟩⟩
    invFun := fun a => ⟨fun i => (a i).val, by
      have h (i : Fin n) := (a i).property
      choose x hx using h
      exact ⟨x, funext hx⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- 合并两组坐标与先取联合像再复制，只是坐标排列不同。 -/
theorem card_joint_copies :
    Nat.card ((copies f n).prod (copies g n)).range = Nat.card (f.prod g).range ^ n := by
  have h : ((copies f n).prod (copies g n)).ker = (copies (f.prod g) n).ker := by
    ext x
    simp [AddMonoidHom.mem_ker, copies, funext_iff, Prod.ext_iff, forall_and]
  rw [← AddSubgroup.index_ker, h, AddSubgroup.index_ker, card_range_copies]

variable [Finite Ω] [Finite A] [Fintype B]

/-- 同一切分下，精确秩逐份相乘。 -/
theorem rank_copies (F : Type*) [Field F] :
    (matrix (copies f n) (copies g n) F).rank = (matrix f g F).rank ^ n := by
  have h := rank_mul_card (copies f n) (copies g n) F
  rw [card_joint_copies, card_range_copies, card_range_copies, ← mul_pow,
    ← rank_mul_card f g F, mul_pow] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos n) h

/-- 任意副本数、任意模数至少为二的纯同余下界。 -/
theorem rank_pow_le_of_modEq (F : Type*) [Field F] [CharZero F] {m : ℕ} (hm : 1 < m)
    (Z : Matrix (Fin n → A) (Fin n → B) ℤ)
    (h : ∀ a b, Z a b ≡ ∏ i, matrix f g ℤ (a i) (b i) [ZMOD (m : ℤ)]) :
    (matrix f g F).rank ^ n ≤ (Z.map (Int.castRingHom F)).rank := by
  rw [← rank_copies]
  apply rank_le_of_modEq _ _ _ hm
  intro a b
  rw [matrix_copies_apply]
  exact h a b

end MathRebase.Cut
