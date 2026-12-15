module

public import MathRebase.GroupCodes.Copies
public import MathRebase.Stability.Integer
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# 整数近似的逐切分渐近界

分母取一。模数可以固定，也可以随 n 改变。允许近似矩阵跨副本相关。
每个 n 都使用同一个切分，结论不涉及几何谱泛函或对切分的积分。
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace MathRebase.Cut

variable {Ω A B : Type*} [AddGroup Ω] [AddGroup A] [AddGroup B]
variable (f : Ω →+ A) (g : Ω →+ B)

theorem joint_injective_copies (hj : Function.Injective (f.prod g)) (n : ℕ) :
    Function.Injective ((copies f n).prod (copies g n)) := by
  intro x y h
  funext i
  exact hj (Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i))

variable [Fintype Ω] [Fintype A] [Fintype B]

/-- n 份的目标平方范数为输入数的 n 次方。此处只计联合观测可识别的输入。 -/
theorem rank_loss_copies (hj : Function.Injective (f.prod g)) (n : ℕ)
    (F : Type*) [Field F] [CharZero F] {m : ℕ} (hm : 1 < m)
    (Z L : Matrix (Fin n → A) (Fin n → B) ℤ)
    (h : ∀ a b, Z a b + L a b ≡ ∏ i, matrix f g ℤ (a i) (b i) [ZMOD (m : ℤ)]) :
    Nat.card Ω ^ n * ((matrix f g F).rank ^ n - (Z.map (Int.castRingHom F)).rank) ≤
      sqError L * (matrix f g F).rank ^ n := by
  have hi := joint_injective_copies f g hj n
  have hb := rank_loss (copies f n) (copies g n) hi F hm Z L
    (fun a b => by rw [matrix_copies_apply]; exact h a b)
  rwa [sqError_matrix _ _ hi, Nat.card_fun, Nat.card_fin, rank_copies] at hb

/-- 相对秩损失，观察到更大秩时按零计。 -/
def relativeLoss (target observed : ℕ) : ℝ := ((target - observed : ℕ) : ℝ) / target

/-- 对每个固定切分，相对平方误差趋零蕴含相对秩损失趋零。 -/
theorem loss_tendsto_zero (hj : Function.Injective (f.prod g))
    (F : Type*) [Field F] [CharZero F] (m : ℕ → ℕ) (hm : ∀ n, 1 < m n)
    (Z L : ∀ n : ℕ, Matrix (Fin n → A) (Fin n → B) ℤ)
    (h : ∀ n a b, Z n a b + L n a b ≡ ∏ i, matrix f g ℤ (a i) (b i) [ZMOD (m n : ℤ)])
    (hL : Tendsto (fun n => (sqError (L n) : ℝ) / (Nat.card Ω : ℝ) ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => relativeLoss ((matrix f g F).rank ^ n)
      ((Z n).map (Int.castRingHom F)).rank) atTop (𝓝 0) := by
  have hr : 0 < (matrix f g F).rank := by
    rw [rank_eq_index]
    exact Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  refine squeeze_zero ?_ ?_ hL
  · intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro n
  rw [relativeLoss, ← Nat.cast_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hr n))
    (Nat.cast_pos.mpr (pow_pos Nat.card_pos n)), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le,
    mul_comm _ (Nat.card Ω ^ n)]
  exact rank_loss_copies f g hj n F (hm n) (Z n) (L n) (h n)

end MathRebase.Cut
