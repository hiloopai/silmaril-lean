module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Scope
public import Silmaril.Logic.Lem.Reconstruction.Language.Pattern

/-! # Shared parameters of simultaneous Lem declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Elaboration
open Pattern (Locals)

variable {ps : List String} {k : Nat}

/-- A common domain and dictionary prefix. Equality of the nominal
requirements is checked even if two dictionary types happen to coincide. -/
structure Sized (ps : List String) (k : Nat) where
  names : List String
  numeric : names ≠ []
  ranges : List (Numeric.Constraint names.length)
  populated : ∃ ν, Numeric.Satisfies ranges ν
  body : Fin k → Numeric.Ty ps.length names.length
  needs : (i : Fin k) → List (Numeric.Class.Need ⟨⟨ps, names⟩, ranges, body i⟩)
  first : Fin k
  same : ∀ i, (needs i).map Numeric.Class.Need.key = (needs first).map Numeric.Class.Need.key ∧
    (needs i).map Numeric.Class.Need.slot = (needs first).map Numeric.Class.Need.slot

abbrev Sized.spec (h : Sized ps k) (i : Fin k) : Numeric.Class.Qualified :=
  ⟨⟨⟨ps, h.names⟩, h.ranges, h.body i⟩, h.needs i⟩

/-- Ordinary, dictionary-passing and length-indexed publications are
different identities in the signature of the next declaration. -/
inductive Members (ps : List String) (k : Nat) where
  | plain (body : Ctx ps.length k)
  | qualified (body : Ctx ps.length k) (needs : List (Classes.Requirement ps.length)) (nonempty : needs ≠ [])
  | sized (header : Sized ps k)

namespace Members

def Index : Members ps k → Type
  | .plain .. | .qualified .. => Unit
  | .sized h => {ν // Numeric.Satisfies h.ranges ν}

theorem populated : (a : Members ps k) → Nonempty a.Index
  | .plain .. | .qualified .. => ⟨()⟩
  | .sized h => let ⟨ν, hv⟩ := h.populated; ⟨⟨ν, hv⟩⟩

def sizes : (a : Members ps k) → a.Index → List (String × Nat)
  | .plain .., _ | .qualified .., _ => []
  | .sized h, ν => Qualified.sizes (h.spec h.first) ν.val

def types : (a : Members ps k) → a.Index → Ctx ps.length k
  | .plain ts, _ | .qualified ts .., _ => ts
  | .sized h, ν => fun i => (h.body i).erase ν.val

/-- In parameter order. The last dictionary is nearest when bound. -/
def dicts : (a : Members ps k) → a.Index → Locals ps.length
  | .plain .., _ => []
  | .qualified _ ds _, _ => ds.map fun r => (Classes.Adapter.dictionaryName r, r.goal.dict)
  | .sized h, ν => Qualified.numeric (h.spec h.first) ν.val

variable (g : Store) (s : Scope) (name : Fin k → String)

def publication (xs : List String) : Members ps k → Publication
  | .plain .. | .qualified .. => {values := xs}
  | .sized .. => {families := xs}

def publish : Members ps k → Store
  | .plain ts => g.add (List.ofFn fun i => (s.key (name i), ⟨ps.length, ts i⟩))
  | .qualified ts ds _ => {g with ordinary := (List.ofFn fun i =>
      .definition (s.key (name i)) ⟨⟨ps.length, ts i⟩, ds⟩) ++ g.ordinary}
  | .sized h => {g with numeric := (List.ofFn fun i => .signature (s.key (name i)) (h.spec i)) ++ g.numeric}

/-- An unsigned ordinary arrow can be supplied. Constrained recursive
members must point to their checks at the earlier specification. -/
def Promised (i : Fin k) : Members ps k → Prop
  | .plain ts =>
    s.pendingFamilies.lookup (name i) = none ∧
    ∀ q ∈ (Qualified.inventory g).spec s (name i), q = (ps, ⟨⟨ps.length, ts i⟩, []⟩)
  | .qualified ts ds _ =>
    (Qualified.inventory g).spec s (name i) = some (ps, ⟨⟨ps.length, ts i⟩, ds⟩)
  | .sized h =>
    s.pendingFamilies.lookup (name i) = some (h.spec i).lower ∧
    (Numeric.Class.specifications g.numeric).lookup (s.key (name i)) = some (h.spec i)

/-- Relation headers carry the specification themselves. Check their
syntax and any preceding promise separately. -/
def Written (i : Fin k) (ty : Surface.Scheme) : Members ps k → Prop
  | .plain ts => SpecifiesIn s.visible ty ⟨ps, ts i⟩
  | .qualified ts ds _ =>
    ∃ h : Classes.Source.SignatureIn s.visible ((Qualified.inventory g).constraints s.visible) ty,
      h.sig.params = ps ∧ h.qualified = ⟨⟨ps.length, ts i⟩, ds⟩
  | .sized h => Qualified.Specifies g s.visible ty (h.spec i)

end Members
end Silmaril.Logic.Lem.Reconstruction.Language.Groups
