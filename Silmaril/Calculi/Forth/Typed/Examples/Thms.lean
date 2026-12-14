module

public import Silmaril.Calculi.Forth.Typed.Thms
public import Silmaril.Calculi.Forth.Typed.Examples.Defs
import Silmaril.Proofs.Calculi.Forth.Typed.Examples

/-! # Successful branches and a well-typed divergent word -/

public section
namespace Silmaril.Calculi.Forth.Typed.Examples

theorem dict_typed : DictTyped spec sig machine.dict := Proofs.dict_typed

theorem primitive_safe : SafePrim spec machine := Proofs.primitive_safe

theorem choose_spec (b : Bool) :
    (choose.denote machine.test (safeHandler primitive_safe) (argument b)).val =
      if b then [.inr 7, .inr 7] else [.inr 9, .inr 9] := by cases b <;> rfl

example : machine.run 7 ⟨choose.erase, [.inl true], []⟩ = some (.ok [.inr 7, .inr 7]) := rfl

example : machine.run 7 ⟨choose.erase, [.inl false], []⟩ = some (.ok [.inr 9, .inr 9]) := rfl

example : machine.run 1 ⟨choose.erase, [], []⟩ = some (.error .underflow) := rfl

/-- Unbounded self recursion from every data stack and continuation. -/
theorem loop_forever (fuel : Nat) (xs : List Cell) (ks : List (Code Cell Name Unit)) :
    machine.run fuel ⟨[.call .loop], xs, ks⟩ = none :=
  Proofs.loop_forever fuel xs ks

/-- The recursive signature checks, yet no finite expansion can start
on the empty stack, regardless of the proposed result type. -/
theorem loop_not_finite (o : Shape Kind) : ¬ Nonempty (Finite spec machine.dict [.call .loop] [] o) :=
  fun ⟨f⟩ => Proofs.loop_not_finite f

end Silmaril.Calculi.Forth.Typed.Examples
