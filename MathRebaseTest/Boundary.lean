module

import MathRebase

/-!
# 空切分、全切分、零份偶校验码及冗余输入
-/

open MathRebase
open scoped Classical

section Boundary

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, AddGroup (G i)]
  [∀ i, Fintype (G i)] (C : AddSubgroup (∀ i, G i))

omit [Fintype ι] [∀ i, Fintype (G i)] in
private theorem empty_kernel : (Code.proj C ∅).ker = ⊤ := by
  apply top_unique
  intro x _
  apply AddMonoidHom.mem_ker.mpr
  funext i
  exact i.property.elim

example : (Code.flatten C ∅ ℂ).rank = 1 := by
  rw [Code.flatten, Cut.rank_eq_index, empty_kernel, top_sup_eq, AddSubgroup.index_top]

example : (Code.flatten C Set.univ ℂ).rank = 1 := by
  have hu : (Code.proj C Set.univᶜ).ker = ⊤ := by
    apply top_unique
    intro x _
    apply AddMonoidHom.mem_ker.mpr
    funext i
    exact (i.property trivial).elim
  rw [Code.flatten, Cut.rank_eq_index, hu, sup_top_eq, AddSubgroup.index_top]

example (leg : Parity.Leg) :
    ((Parity.flatten leg (Parity.tensor (n := 0))).map (Int.castRingHom ℂ)).rank = 1 := by
  rw [Parity.rank_tensor, pow_zero]

-- 两边都只读取第一位，第二位造成重复输入，联合像大小仍为二。
example : let f := AddMonoidHom.fst (ZMod 2) (ZMod 2)
    mutualInfo f f = 1 := by
  intro f
  have hs : Function.Surjective f := fun b => ⟨(b, 0), rfl⟩
  rw [← Cut.log_rank_eq_mutualInfo _ _ ℂ, Cut.rank_eq_index, sup_idem, AddSubgroup.index_ker,
    f.range_eq_top.mpr hs, AddSubgroup.card_top, Nat.card_zmod]
  norm_num [Real.logb_self_eq_one]

end Boundary
