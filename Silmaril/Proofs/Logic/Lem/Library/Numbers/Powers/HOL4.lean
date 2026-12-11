module

public import Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Defs
import Silmaril.Logic.Lem.Shallow.Manual
import Silmaril.Logic.Lem.Recursion.NatMatch.Thms
import Mathlib.Data.BitVec
import all Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! # Structural equality, parity and modular exponentiation -/

namespace Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Proofs
open Elaboration
open scoped Shallow
noncomputable section

variable (q r : Int → Int)

private def cmp : Nat → Nat → Bool := Shallow.Manual.cmp ⟨Nat, 0⟩
private def test (j : Nat) : Bool := cmp (j % 2) 0
private def wrap {w : Nat} (b : BitVec w) (n : Nat) :=
  if decide (n < 0) then 1 else if cmp n 0 then 1 else
  Recursion.NatMatch.square test (· * ·) 1 b n
private theorem even (j : Nat) : test j = true ↔ j % 2 = 0 :=
  Shallow.Manual.cmp_iff ⟨Nat, 0⟩ _ _

private theorem wrap_eq {w : Nat} (b : BitVec w) (n : Nat) :
    wrap b n = BitVec.ofNat w (b.toNat ^ n) := by
  have z : cmp n 0 = true ↔ n = 0 := Shallow.Manual.cmp_iff ⟨Nat, 0⟩ _ _
  simp only [← word_eq, BitVec.pow_eq, wrap, decide_eq_true_eq, Nat.not_lt_zero, ite_false, z]
  rw [Recursion.NatMatch.square_eq_pow test (fun j _ => even j)]
  cases n <;> simp

set_option maxRecDepth 40000 in
private theorem code : read q r = some (wrap, wrap) := by lem_rfl

public theorem agrees : read q r = some (Examples.pow32, Examples.pow64) := by
  have h32 : @wrap 32 = Examples.pow32 :=
    funext fun b => funext fun n => (wrap_eq b n).trans (Examples.modular32 b n).symm
  have h64 : @wrap 64 = Examples.pow64 :=
    funext fun b => funext fun n => (wrap_eq b n).trans (Examples.modular64 b n).symm
  rw [code, h32, h64]

attribute [local irreducible] Examples.pow32 Examples.pow64

private theorem observe {p fs} (b : DevelopmentWith p D fs)
    (h : exports b = some (Examples.pow32, Examples.pow64)) :
    op32.Realized b.world.frame ∧ op64.Realized b.world.frame := by
  unfold exports at h
  split at h
  · rename_i a c _ _
    split at h
    · rename_i keys
      obtain ⟨h32, h64⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨(Op.realized_iff (e := op32) a keys.1).mpr h32,
        (Op.realized_iff (e := op64) c keys.2).mpr h64⟩
    · cases h
  · cases h

attribute [local irreducible] linked

public theorem realized : ∃ d, linked q r = .ok d ∧
    op32.Realized d.world.frame ∧ op64.Realized d.world.frame := by
  have h := agrees q r
  unfold read at h
  cases e : linked q r with
  | error _ => rw [e] at h; cases h
  | ok b => rw [e] at h; exact ⟨b, rfl, observe b h⟩

end
end Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Proofs
