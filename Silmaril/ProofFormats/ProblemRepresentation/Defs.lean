module

public import Silmaril.Formats.PER.Defs

/-! A representation has a partial decoder into a typed problem. Decoded equality
and equality of model predicates give two different observations of that problem. -/

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation

open Silmaril.Formats (PER)

universe u v w

variable {Raw Core : Type} {M : Type u} {N : Type v} {K : Type w}

/-- Decide equality of two successful decodings. Failure on either side gives false. -/
def checkEquivalent [DecidableEq Core] (decode : Raw → Option Core) (a b : Raw) : Bool :=
  match decode a, decode b with
  | some x, some y => decide (x = y)
  | _, _ => false

/-- Refinement keeps the same model and can only discard models. The stronger
problem is on the left. This is inclusion of sets of models. -/
def Refines (p q : M → Prop) : Prop := ∀ m, p m → q m

/-- The observations of a typed problem agree at every model. -/
def modelPER (holds : Core → M → Prop) : PER Core where
  rel a b := ∀ m, holds a m ↔ holds b m
  laws.symm := by intro a b h m; exact (h m).symm
  laws.trans := by intro a b c h k m; exact (h m).trans (k m)

/-- Compare the model predicates of two successfully decoded problems. -/
def DecodedRefines (holds : Core → M → Prop) (decode : Raw → Option Core) : Raw → Raw → Prop :=
  (EncRel.ofDecoder decode).Lift (fun a b => Refines (holds a) (holds b))

/-- A specified model transformation preserves satisfaction. The map is data,
so it can be applied to a witness and composed with another transformation. -/
structure ModelMap (p : M → Prop) (q : N → Prop) where
  map : M → N
  preserves : ∀ m, p m → q (map m)

namespace ModelMap

variable {p q : M → Prop} {r : N → Prop} {s : K → Prop}

def ofRefines (h : Refines p q) : ModelMap p q := ⟨id, h⟩

protected def id (p : M → Prop) : ModelMap p p := ofRefines (fun _ h => h)

def comp (f : ModelMap p r) (g : ModelMap r s) : ModelMap p s :=
  ⟨g.map ∘ f.map, fun m h => g.preserves _ (f.preserves m h)⟩

end ModelMap
end Silmaril.ProofFormats.ProblemRepresentation
