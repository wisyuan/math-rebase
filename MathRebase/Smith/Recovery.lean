module

public import MathRebase.Smith.Diagonal

/-!
# 由各素数幂上的熵恢复非零 Smith 因子

因子按整除顺序排列，数量也允许未知。相邻精度的熵增量给出赋值的累积分布。
在固定素数处取足够大的精度得到因子总数。每列赋值已经有序，故累积分布决定
该列的每一项。最后用素因子分解的唯一性拼合各列。
-/

@[expose] public section

noncomputable section
namespace MathRebase.Smith

/-- 只保存非零 Smith 因子。原矩阵的行列数需要另行给定。 -/
structure Factors where
  size : ℕ
  value : Fin size → ℕ
  nonzero : ∀ i, value i ≠ 0
  chain : ∀ i j, i ≤ j → value i ∣ value j

def Factors.reading (D : Factors) (p : ℕ) [Fact p.Prime] (k : ℕ) :=
  entropy (diagonal D.value p k)

def SameReadings (D E : Factors) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), D.reading p k = E.reading p k

variable {D E : Factors}

theorem SameReadings.counts (h : SameReadings D E) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Finset.univ.filter (fun i => (D.value i).factorization p ≤ k)).card =
    (Finset.univ.filter (fun i => (E.value i).factorization p ≤ k)).card := by
  have hp : p.Prime := Fact.out
  have hlog : 0 < Real.logb 2 p := Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ hlog.ne'
  rw [← entropy_step D.value p k D.nonzero, ← entropy_step E.value p k E.nonzero]
  exact congrArg₂ (· - ·) (h p (k + 1)) (h p k)

theorem SameReadings.size_eq (h : SameReadings D E) : D.size = E.size := by
  let u := fun i => (D.value i).factorization 2
  let v := fun i => (E.value i).factorization 2
  let k := max (Finset.univ.sup u) (Finset.univ.sup v)
  have hu : ∀ i ∈ Finset.univ, u i ≤ k := fun _ hi =>
    le_trans (Finset.le_sup hi) (le_max_left _ _)
  have hv : ∀ i ∈ Finset.univ, v i ≤ k := fun _ hi =>
    le_trans (Finset.le_sup hi) (le_max_right _ _)
  have hc := h.counts 2 k
  rw [Finset.filter_true_of_mem hu, Finset.filter_true_of_mem hv,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  exact hc

private theorem ordered_le {r : ℕ} {u v : Fin r → ℕ} (hu : Monotone u) (hv : Monotone v)
    (h : ∀ k, (Finset.univ.filter (fun i => u i ≤ k)).card =
      (Finset.univ.filter (fun i => v i ≤ k)).card) (i : Fin r) : u i ≤ v i := by
  by_contra! hi
  have hs : Finset.univ.filter (fun j => u j ≤ v i) ⊆
      Finset.univ.filter (fun j => v j ≤ v i) := by
    intro j hj
    have hju := (Finset.mem_filter.mp hj).2
    have hji : j ≤ i := le_of_not_ge fun hij => hi.not_ge ((hu hij).trans hju)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv hji⟩
  have he := Finset.eq_of_subset_of_card_le hs (h (v i)).ge
  have hmem : i ∈ Finset.univ.filter (fun j => u j ≤ v i) := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  exact hi.not_ge (Finset.mem_filter.mp hmem).2

theorem Factors.valuation_monotone (X : Factors) (p : ℕ) :
    Monotone (fun i => (X.value i).factorization p) := by
  intro i j hij
  exact ((Nat.factorization_le_iff_dvd (X.nonzero i) (X.nonzero j)).mpr (X.chain i j hij)) p

/-- 全体素数幂精度下的输出熵唯一确定有序非零因子，包含空列表。 -/
theorem factors_eq_of_same_readings (h : SameReadings D E) : D = E := by
  have hs := h.size_eq
  obtain ⟨r, d, hd, cd⟩ := D
  obtain ⟨s, e, he, ce⟩ := E
  change r = s at hs
  subst s
  suffices hde : d = e by subst e; rfl
  funext i
  apply Nat.eq_of_factorization_eq (hd i) (he i)
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    have hu := (Factors.mk r d hd cd).valuation_monotone p
    have hv := (Factors.mk r e he ce).valuation_monotone p
    exact le_antisymm (ordered_le hu hv (h.counts p) i)
      (ordered_le hv hu (fun k => (h.counts p k).symm) i)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

end MathRebase.Smith
