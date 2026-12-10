module

public import Silmaril.Logic.Lem.Directives.Linker.Body

/-! # Finite agreement checks for monomorphic Boolean representations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration

/-- Extensional comparison for a sequence of Boolean arguments and a Boolean
result. Both values at every argument position must be checked. -/
def truthTable {D : TypeModel} {δ : TyEnv 0} :
    (a : Ty 0) → (f g : @Val 0 D δ a) → Option (PLift (f = g))
  | .bool, f, g => match (inferInstance : DecidableEq Bool) f g with
    | .isTrue h => some ⟨h⟩
    | .isFalse _ => none
  | .arr .bool b, f, g => do
    let ⟨hf⟩ ← truthTable (D := D) (δ := δ) b (f false) (g false)
    let ⟨ht⟩ ← truthTable (D := D) (δ := δ) b (f true) (g true)
    return ⟨funext (fun x => Bool.casesOn x hf ht)⟩
  | _, _, _ => none

/-- Comparing one type assignment suffices only for an *empty* parameter
list. Bound the number of Boolean arguments to limit exponential search. -/
def verifyBoolean (limit : Nat) : Verifier
  | w, _, ⟨[], a⟩, c, _, b => do
    guard (arity a ≤ limit)
    let _ := w.types
    let ⟨eq⟩ ← truthTable (D := w.types) (δ := Fin.elim0) a (b.value w.runtime Fin.elim0) (w.runtime _ c Fin.elim0)
    return ⟨funext fun δ => by rw [show δ = Fin.elim0 from funext fun i => i.elim0]; exact eq⟩
  | _, _, ⟨_ :: _, _⟩, _, _, _ => none

end Silmaril.Logic.Lem.Directives.Linker
