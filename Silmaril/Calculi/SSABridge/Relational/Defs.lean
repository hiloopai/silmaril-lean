module

public import Silmaril.Calculi.SSABridge.Regions.Defs
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms

/-! # Neel Krishnaswami's relational model in native runtime values

The instructions use unit state. A pure instruction returns exactly its image
and an effectful instruction returns any member of its result relation.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Relational

open Isotope (Value)

universe u
variable {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{u})

/-- Retain the base type as a tag, even if two carriers happen to coincide. -/
abbrev Atom := Σ b : S.Base, I.base b

/-- Inject each type of the source interpretation into native runtime values. -/
def pack : (A : S.Ty) → I.ty A → Value (Atom I)
  | .base b, x => .atom ⟨b, x⟩
  | .unit, _ => .unit
  | .prod A B, x => .pair (pack A x.1) (pack B x.2)
  | .zero, x => PEmpty.elim x
  | .sum A _, .inl x => .inl (pack A x)
  | .sum _ B, .inr x => .inr (pack B x)

/-- The most recent member of the context product becomes slot zero. -/
def environment : (Γ : SSA.Ctx S) → I.ctx Γ → Isotope.LetIter.Semantics.BoundEnv (Atom I) Γ.length
  | [], _ => Fin.elim0
  | A :: Γ, d => Isotope.LetIter.Semantics.extend (environment Γ d.1) (pack I A d.2)

/-- Graph of the typed instruction interpretation. A malformed input has no step. -/
def step : Op S → Value (Atom I) → Unit → Value (Atom I) → Unit → Prop
  | .pure p, v, _, w, _ => ∃ x, pack I (S.psrc p) x = v ∧ pack I (S.ptrg p) (I.pop p x) = w
  | .imp f, v, _, w, _ => ∃ x y, pack I (S.esrc f) x = v ∧ y ∈ I.eop f x ∧ pack I (S.etrg f) y = w

end Silmaril.Calculi.SSABridge.Relational
