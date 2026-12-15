module

public import MathRebase.GroupCodes.Copies
public import Mathlib.Basic.Complex.Basic

/-!
# 三位二元偶校验码

`tensor` 逐份检查偶校验条件。`flatten` 用同一个三阶张量给出三个展开矩阵，
每次让单独的顶点作为列。每个展开的列数恰为 2^n，因而秩下界也是等式。
-/

@[expose] public section

namespace MathRebase.Parity

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit
abbrev Pairs (n : ℕ) := Fin n → Bit × Bit

inductive Leg where
  | first | second | third
  deriving DecidableEq, Repr

variable {n : ℕ}

/-- 以整数系数表示的 n 份偶校验码张量。 -/
def tensor (x y z : Word n) : ℤ :=
  ∏ i, if x i + y i + z i = 0 then (1 : ℤ) else 0

/-- 将指定的顶点放在列侧，其余两个顶点合并为行。 -/
def flatten (leg : Leg) (T : Word n → Word n → Word n → ℤ) :
    Matrix (Pairs n) (Word n) ℤ :=
  Matrix.of fun p z =>
    let x := fun i => (p i).1
    let y := fun i => (p i).2
    match leg with
    | .first => T z x y
    | .second => T x z y
    | .third => T x y z

def checkBit : Bit × Bit →+ Bit := AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _

/-- 单份在两侧分别读出输入和校验位。 -/
theorem rank_single :
    (Cut.matrix (AddMonoidHom.id (Bit × Bit)) checkBit ℂ).rank = 2 := by
  rw [Cut.rank_of_injective _ _ _ (fun _ _ h => h)]
  have hs : Function.Surjective checkBit := fun b => ⟨(b, 0), by simp [checkBit]⟩
  rw [checkBit.range_eq_top.mpr hs, AddSubgroup.card_top, Nat.card_eq_fintype_card]
  exact ZMod.card 2

private theorem parity_iff : ∀ x y z : Bit, x + y + z = 0 ↔ x + y = z := by decide

private theorem entry (p : Bit × Bit) (z : Bit) :
    Cut.matrix (AddMonoidHom.id (Bit × Bit)) checkBit ℤ p z =
      if p.1 + p.2 + z = 0 then 1 else 0 := by
  simp [Cut.matrix, Cut.compatible, checkBit, parity_iff]

/-- 实际的坐标展开恰好是一般定理中的矩阵幂。 -/
theorem flatten_tensor (leg : Leg) :
    flatten leg (tensor (n := n)) =
      Cut.matrix (Cut.copies (AddMonoidHom.id (Bit × Bit)) n) (Cut.copies checkBit n) ℤ := by
  ext p z
  rw [Cut.matrix_copies_apply]
  cases leg <;> simp [flatten, tensor, entry, add_comm, add_left_comm]

/-- 对同一个整系数张量，只要逐项保持奇偶性，三种切分就都保持满列秩。
这个命题只涉及矩阵秩。 -/
theorem rank_eq_of_mod_two (T : Word n → Word n → Word n → ℤ)
    (h : ∀ x y z, T x y z ≡ tensor x y z [ZMOD 2]) (leg : Leg) :
    ((flatten leg T).map (Int.castRingHom ℂ)).rank = 2 ^ n := by
  have hz (a : Pairs n) (b : Word n) :
      flatten leg T a b ≡ flatten leg tensor a b [ZMOD 2] := by
    cases leg <;> exact h _ _ _
  apply le_antisymm
  · apply (Matrix.rank_le_card_width _).trans_eq
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · conv_lhs => rw [← rank_single, ← Cut.rank_copies]
    apply Cut.rank_le_of_modEq _ _ ℂ (m := 2) (by decide)
    rw [← flatten_tensor leg]
    exact hz

/-- 原张量本身，含 n = 0 的边界情形。 -/
theorem rank_tensor (n : ℕ) (leg : Leg) :
    ((flatten leg (tensor (n := n))).map (Int.castRingHom ℂ)).rank = 2 ^ n :=
  rank_eq_of_mod_two tensor (fun _ _ _ => Int.ModEq.refl _) leg

end MathRebase.Parity
