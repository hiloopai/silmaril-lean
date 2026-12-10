module

public import Silmaril.Logic.Lem.Numeric.Adapter.Check
public import Silmaril.Logic.Lem.Numeric.Adapter.Call
public import Silmaril.Logic.Lem.Numeric.Adapter.Declaration

/-! # The numeric component of the standard Lem file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration
open Core (TypeModel)

def rules (target : Surface.Target) (T : TypeModel) : Rules where
  target := target
  builtins := vectorHead :: scalarTypes
  basis := Basis.on (Vector.model T)
  step w ns ps ls Γ e a t cs := vectorStep T w ps ls Γ e a t cs ∨ Annotated w.frag ns ps ls Γ e t cs
  declaration w s d p v := Specification s d.val p ∧ w = v

variable {target : Surface.Target} {T : TypeModel} {w : World} {r : Rules}

/-- The same inclusion can supply the vector view to the pattern resolver. -/
def operations (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T) : Operations T w r where
  policy := hr
  types := hd
  vec := includeThrough (i.includes hr hd) (Basis.onSelf (Vector.model T))
  permits _ _ _ _ _ _ _ _ h := i.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.inl h)

def adapter (target : Surface.Target) (T : TypeModel) :
    Elaboration.Adapter (rules target T) (Vector.types T) := fun r i => {
  plan _ s d := (specification s d.val).map (·.map Subtype.val)
  install w hr _ s d p _ := match specification s d.val with
    | none => none
    | some (.error e) => some (.error e)
    | some (.ok ⟨expected, effect⟩) =>
      if eq : expected = p then
        some (.ok ⟨w, .id w, r, hr, i.rules.2.2.1 _ _ _ _ _ ⟨eq ▸ effect, rfl⟩⟩)
      else some (reject d.span "incorrect numeric publication")
  expression w hr hd ns ps go ls Γ e hint :=
    (operations i hr hd).hook ns ps go ls Γ e hint <|>
    annotationHook hr (fun _ _ _ _ _ _ _ _ h => i.rules.2.2.2 w.frame _ _ _ _ _ _ _ _ (.inr h))
      ns ps go ls Γ e hint }

/-- Use the same hooks on an enclosing datatype model that retains the two
initial interpretations. See `Vector.types_eq`. -/
def adapterAt (target : Surface.Target) (D : TypeModel) (h : Vector.types D = D) :
    Elaboration.Adapter (rules target D) D :=
  Eq.mp (congrArg (Elaboration.Adapter (rules target D)) h) (adapter target D)

end Silmaril.Logic.Lem.Numeric.Adapter
