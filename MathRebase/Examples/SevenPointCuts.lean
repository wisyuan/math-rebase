module

public import MathRebase.Examples.SevenPoint

/-!
# 七点码全部无序切分

固定 A 在第二侧。第一侧由 B、C、Z、W、X、Y 的六个布尔值指定，排除空集。
被遮住的坐标补零，两个互补观测合起来仍能读出输入。用核大小求秩，
再通过一般定理转为以比特计的互信息。
-/

@[expose] public section

namespace MathRebase.SevenPoint

abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool
abbrev Mask := Bool × Six
abbrev Split := {s : Six // s ≠ (false, false, false, false, false, false)}
def wxy : Six := (false, false, false, true, true, true)

theorem split_count : Fintype.card Split = 63 := by decide

def flip : Mask → Mask
  | (a,b,c,z,w,x,y) => (!a,!b,!c,!z,!w,!x,!y)

abbrev Output (G : Type*) := G × G × G × G × G × G × G

variable (G : Type*) [AddCommGroup G]

def keep (b : Bool) : G →+ G := if b then AddMonoidHom.id _ else 0

/-- 保留指定坐标，其余位置补零。 -/
def observe (s : Mask) : Input G →+ Output G :=
  let (a,b,c,z,w,x,y) := s
  let u : Input G →+ G := AddMonoidHom.fst _ _
  let v : Input G →+ G := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  let t : Input G →+ G := (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
  ((keep G a).comp u).prod <| ((keep G b).comp v).prod <| ((keep G c).comp t).prod <|
    ((keep G z).comp (u + v + t)).prod <| ((keep G w).comp (u + v)).prod <|
    ((keep G x).comp (u + t)).prod ((keep G y).comp (v + t))

private theorem visible (b : Bool) {u v : G} (h : keep G b u = keep G b v)
    (h' : keep G (!b) u = keep G (!b) v) : u = v := by
  cases b
  · exact h'
  · exact h

theorem joint_injective (s : Mask) :
    Function.Injective ((observe G s).prod (observe G (flip s))) := by
  intro x y h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  refine Prod.ext (visible G s.1 ?_ ?_) (Prod.ext (visible G s.2.1 ?_ ?_)
    (visible G s.2.2.1 ?_ ?_))
  · exact congrArg Prod.fst ha
  · exact congrArg Prod.fst hb
  · exact congrArg (fun z => z.2.1) ha
  · exact congrArg (fun z => z.2.1) hb
  · exact congrArg (fun z => z.2.2.1) ha
  · exact congrArg (fun z => z.2.2.1) hb

variable [Fintype G] [DecidableEq G]

set_option synthInstance.maxSize 1024 in
local instance : DecidableEq (Output G) := inferInstance

def zeroCount (s : Mask) :=
  (Finset.univ.filter (fun x => observe G s x = 0)).card

theorem card_ker (s : Mask) : Nat.card (observe G s).ker = zeroCount G s := by
  change Nat.card {x // observe G s x = 0} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

def rankByCount (s : Six) : ℕ :=
  let t := (false, s)
  Fintype.card (Input G) / (zeroCount G t * zeroCount G (flip t))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem table : ∀ s : Six, rankByCount (ZMod 4) s =
    (if s = wxy then 2 else 1) * rankByCount Klein s := by
  decide +kernel

theorem rank_eq_count (s : Six) :
    (Cut.matrix (observe G (false,s)) (observe G (flip (false,s))) ℂ).rank = rankByCount G s := by
  have h := Cut.rank_mul_kernels _ _ ℂ (joint_injective G (false,s))
  dsimp only [rankByCount]
  rw [← card_ker, ← card_ker, ← Nat.card_eq_fintype_card, ← h,
    Nat.mul_div_cancel _ (Nat.mul_pos Nat.card_pos Nat.card_pos)]

/-- 每一个有限核计数都对应真正的互信息。 -/
theorem info_eq_count (s : Six) :
    mutualInfo (observe G (false,s)) (observe G (flip (false,s))) =
      Real.logb 2 (rankByCount G s) := by
  rw [← Cut.log_rank_eq_mutualInfo _ _ ℂ, rank_eq_count]

/-- 全部 63 个无序切分中，只有 WXY 对 ABCZ 这一刀多出一比特。 -/
theorem all_splits (s : Split) :
    mutualInfo (observe (ZMod 4) (false,s.val)) (observe (ZMod 4) (flip (false,s.val))) =
      mutualInfo (observe Klein (false,s.val)) (observe Klein (flip (false,s.val))) +
        if s.val = wxy then 1 else 0 := by
  rw [info_eq_count, info_eq_count, table]
  by_cases hs : s.val = wxy
  · have hpos : 0 < rankByCount Klein s.val := by
      rw [← rank_eq_count, Cut.rank_eq_index]
      exact Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
    rw [ite_eq_left hs, ite_eq_left hs, Nat.cast_mul,
      Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr hpos.ne')]
    norm_num [Real.logb_self_eq_one, add_comm]
  · simp [hs]

end MathRebase.SevenPoint
