module

public import MathRebase.GroupCodes.Entropy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.NormNum

/-!
# Smith 形式的精度测量

输入是一组已知的正对角因子。去掉恒为零的行列不会改变输出熵。
这里不假定能从任意整数矩阵算法化地算出 Smith 分解。
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace MathRebase.Smith

/-- 可逆换基、去掉无效输入、补入恒零输出均保持熵。 -/
theorem entropy_factor {U V A B : Type*} [AddGroup U] [AddGroup V]
    [AddGroup A] [AddGroup B] [Fintype U] [Fintype A]
    (u : U →+ A) (f : A →+ B) (v : B →+ V)
    (hu : Function.Surjective u) (hv : Function.Injective v) :
    entropy (v.comp (f.comp u)) = entropy f := by
  have he : (f.comp u).range = f.range := by
    rw [AddMonoidHom.range_comp, u.range_eq_top.mpr hu, ← f.range_eq_map]
  rw [entropy_hom, entropy_hom, AddMonoidHom.range_comp, he,
    ← Nat.card_congr (f.range.equivMapOfInjective v hv).toEquiv]

theorem gcd_prime_power {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (k : ℕ) :
    Nat.gcd (p ^ k) d = p ^ min k (d.factorization p) := by
  apply Nat.dvd_antisymm
  · obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) d)
    rw [he]
    apply Nat.pow_dvd_pow
    apply le_min hj
    rw [← hp.pow_dvd_iff_le_factorization hd, ← he]
    exact Nat.gcd_dvd_right _ _
  · exact Nat.dvd_gcd (Nat.pow_dvd_pow _ (min_le_left _ _))
      ((hp.pow_dvd_iff_le_factorization hd).mpr (min_le_right _ _))

variable {ι : Type*} (d : ι → ℕ) (p k : ℕ)

def diagonal : (ι → ZMod (p ^ k)) →+ (ι → ZMod (p ^ k)) where
  toFun x i := d i • x i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [smul_add]

variable [Fintype ι]

/-- 模 p^k 时的可见位数，以 p 为底。 -/
def profile := ∑ i, (k - (d i).factorization p)

/-- 增加一位精度时，恰好能看到赋值不超过 k 的那些因子。 -/
theorem profile_step :
    profile d p (k + 1) = profile d p k +
      (Finset.univ.filter (fun i => (d i).factorization p ≤ k)).card := by
  rw [profile, profile, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

variable [Fact p.Prime]

theorem card_range (hd : ∀ i, d i ≠ 0) :
    Nat.card (diagonal d p k).range = p ^ profile d p k := by
  let coord (i : ι) : ZMod (p ^ k) →+ ZMod (p ^ k) := nsmulAddMonoidHom (d i)
  let e : (diagonal d p k).range ≃ ((i : ι) → (coord i).range) := {
    toFun := fun a i => ⟨a.val i, by
      obtain ⟨x, hx⟩ := a.property
      exact ⟨x i, congrFun hx i⟩⟩
    invFun := fun a => ⟨fun i => (a i).val, by
      have h (i : ι) := (a i).property
      choose x hx using h
      exact ⟨x, funext hx⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e, Nat.card_pi, profile, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hp : p.Prime := Fact.out
  dsimp only [coord]
  rw [IsAddCyclic.card_nsmulAddMonoidHom_range, Nat.card_zmod,
    gcd_prime_power hp (hd i), Nat.pow_div (min_le_left _ _) hp.pos]
  congr 1
  omega

variable [DecidableEq ι]

/-- 香农熵以比特计。 -/
theorem entropy_diagonal (hd : ∀ i, d i ≠ 0) :
    entropy (diagonal d p k) = (profile d p k : ℝ) * Real.logb 2 p := by
  rw [entropy_hom, card_range d p k hd, Nat.cast_pow, Real.logb_pow]

theorem entropy_step (hd : ∀ i, d i ≠ 0) :
    entropy (diagonal d p (k + 1)) - entropy (diagonal d p k) =
      ((Finset.univ.filter (fun i => (d i).factorization p ≤ k)).card : ℝ) *
        Real.logb 2 p := by
  rw [entropy_diagonal d p _ hd, entropy_diagonal d p _ hd, profile_step, Nat.cast_add,
    add_mul, add_sub_cancel_left]

/-- 对角因子 1 和 p^e。 -/
def pair (p e : ℕ) (i : Bool) := if i then p ^ e else 1

theorem entropy_pair (e : ℕ) :
    entropy (diagonal (pair p e) p k) = ((k + (k - e) : ℕ) : ℝ) * Real.logb 2 p := by
  have hp : p.Prime := Fact.out
  have hd (i : Bool) : pair p e i ≠ 0 := by
    cases i <;> simp [pair, hp.ne_zero]
  rw [entropy_diagonal _ p _ hd]
  simp [profile, pair, hp.factorization_pow, Nat.add_comm]

theorem same_mod_p :
    entropy (diagonal (pair p 1) p 1) = entropy (diagonal (pair p 2) p 1) := by
  rw [entropy_pair, entropy_pair]

theorem gap_mod_p_sq :
    entropy (diagonal (pair p 1) p 2) - entropy (diagonal (pair p 2) p 2) = Real.logb 2 p := by
  rw [entropy_pair, entropy_pair, ← sub_mul]
  norm_num

end MathRebase.Smith
