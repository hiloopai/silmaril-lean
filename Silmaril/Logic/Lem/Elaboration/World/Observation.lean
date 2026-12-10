module

public import Silmaril.Logic.Lem.Core.Defs

/-! # Positive observations about actual interpretations of primitive symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- An observation cannot authorize a source spelling. A definition key
is only a hint for lookup. The quotient case certifies the scheme,
carrier and actual value on every parameter assignment. -/
inductive Observation {D : TypeModel} (s : Scheme) (v : (δ : TyEnv s.arity) → @Val _ D δ s.body) where
  | opaque
  | definition (key : List String)
  | quotient (a : Ty 0) (scheme : s = ⟨0, .arr a (.arr a a)⟩)
      (carrier : @Val _ D Fin.elim0 a = Nat) (law : ∀ δ, HEq (v δ) Nat.div)

variable {D : TypeModel} {F G : Fragment} {M : @Model D F} {N : @Model D G}

abbrev Observe (M : @Model D F) := (s : Scheme) → (c : F.Const s) → Observation s (M s c)

def Observe.unknown : Observe M := fun _ _ => .opaque

def Observe.sum (x : Observe M) (y : Observe N) : Observe (@Model.sum D _ _ M N)
  | s, .inl c => x s c
  | s, .inr c => y s c

end Silmaril.Logic.Lem.Elaboration
