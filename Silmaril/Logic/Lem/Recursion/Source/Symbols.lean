module

public import Silmaril.Logic.Lem.Core.Library.Symbols
public import Silmaril.Logic.Lem.Recursion.Lowering.Defs

/-! # Compare fresh recursive symbols by member, even when their schemes coincide -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signature
open Core
variable {n k : Nat} (S : Signature n k)

def slot : {s : Scheme} → S.Symbol s → Fin k
  | _, .fn i => i

theorem eq_slot {s t : Scheme} (x : S.Symbol s) (y : S.Symbol t) :
    S.slot x = S.slot y → HEq x y := by
  cases x; cases y; intro eq; cases eq; rfl

def symbolEq : S.fragment.SymbolEq := fun _ x y =>
  if e : S.slot x = S.slot y then some ⟨eq_of_heq (eq_slot S x y e)⟩ else none

theorem symbolEq_iff {s : Scheme} (x y : S.Symbol s) :
    (S.symbolEq s x y).isSome ↔ x = y := by
  unfold symbolEq; split
  · exact ⟨fun _ => eq_of_heq (eq_slot S x y ‹_›), fun _ => rfl⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; rintro rfl; contradiction

end Silmaril.Logic.Lem.Recursion.Signature
