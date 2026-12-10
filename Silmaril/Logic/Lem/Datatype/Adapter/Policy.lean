module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Family

/-! # Shared policy and automatic pattern views for the designated runtime -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

abbrev Prepared.Member (P : Prepared) := {g // g ∈ P.families}

def Prepared.constructor? (P : Prepared) (key : Key) :
    Option (Σ g : P.Member, g.val.schema.group.ConstructorId) :=
  P.families.attach.findSome? fun g => (g.val.schema.group.constructor? key).map (⟨g, ·⟩)

def Prepared.field? (P : Prepared) (key : Key) :
    Option (Σ g : P.Member, g.val.schema.group.FieldId) :=
  P.families.attach.findSome? fun g => (g.val.schema.group.field? key).map (⟨g, ·⟩)

def Prepared.sized (P : Prepared) (ns : Namespace) (p : Surface.Path) : Bool :=
  match ctorKey ns p >>= P.constructor? with
  | none => false
  | some id => id.1.val.schema.header.lengths != 0

def Prepared.rules (P : Prepared) (target : Surface.Target) : Rules where
  target
  builtins := P.builtins
  basis
  declaration := Declaration P
  step := Step P
  reserved ns e := match e with | .ident p => P.sized ns p | _ => false

/-- Pass the component's inclusion in the current runtime. This works
unchanged in nested scopes and in a continuation from typed imports. -/
def Prepared.resolver (P : Prepared) {D : TypeModel} {F : Fragment} {M : @Model D F}
    [@Pattern.Observations D] {n : Nat} (ns : Namespace)
    (f : Pattern.Includes M (basis D).reference)
    (R : Pattern.Resolver M n) (hd : D = P.types := by rfl) : Pattern.Resolver M n :=
  P.families.attach.foldr (fun (g : P.Member) r =>
    let h : g.val.schema.group.Realizes D := hd.symm ▸ P.realizes _ g.property
    Group.resolver (includeThrough f (inclusion h)) r (ctorKey ns) (fieldKey ns)) R

/-- Frame-indexed evidence for a pattern-linker Profile. -/
structure Views (P : Prepared) (v : Frame) where
  types : v.types = P.types
  includes : @Pattern.Includes v.types _ _ v.runtime (basis v.types).reference

def Views.extend {P : Prepared} {v : Frame} (V : Views P v) (ns : Namespace)
    [@Pattern.Observations v.types] {n : Nat}
    (R : @Pattern.Resolver v.types _ _ v.runtime n) : @Pattern.Resolver v.types _ _ v.runtime n :=
  P.resolver ns V.includes R V.types

def Prepared.views (P : Prepared) {t : Surface.Target} {r : Rules}
    (i : Component (P.rules t) r P.types) (w : World) (hr : w.rules = some r) (hd : w.types = P.types) :
    Views P w.frame :=
  let m : Component (P.rules t) r w.types := hd.symm ▸ i
  ⟨hd, m.includes hr rfl⟩

/-- The entire numeric scheme at a visible constructor, suitable for clients
which solve symbolic lengths before Core specialization. -/
def Prepared.family? (P : Prepared) {F : Fragment} {M : @Model P.types F}
    (ns : Namespace) (f : @Pattern.Includes P.types _ _ M (basis P.types).reference)
    (p : Surface.Path) : Option (Numeric.Family F) := do
  let _ := P.types
  let ⟨g, i, c⟩ ← ctorKey ns p >>= P.constructor?
  let m := includeThrough f (inclusion (P.realizes _ g.property))
  return (g.val.schema.group.ctorFamily i c).map m.hom

/-- Evidence supplied by a component of the combined policy. -/
structure Runtime (P : Prepared) (w : World) where
  target : Surface.Target
  policy : Rules
  rules : w.rules = some policy
  types : w.types = P.types
  component : Component (P.rules target) policy w.types

namespace Runtime
variable {P : Prepared} {w : World} (C : Runtime P w) {n : Nat}

def use (b : Branch w.types n) : @Pattern.Includes w.types _ _ w.runtime b.law.model :=
  includeThrough (C.component.includes C.rules rfl) (inclusion b.law)

def branch (m : P.Member) (i : m.val.schema.header.Index) (c : m.val.schema.group.Tag i)
    (ν : Sizes m.val.schema.header.lengths) (σ : Fin m.val.schema.header.params → Ty n) :
    Branch w.types n :=
  ⟨_, _, C.types.symm ▸ P.realizes _ m.property, i, c, ν, σ⟩

def record (m : P.Member) (i : m.val.schema.header.Index) (ν : Sizes m.val.schema.header.lengths)
    (σ : Fin m.val.schema.header.params → Ty n) : Option (Record P w.types n) :=
  match e : (m.val.schema.group.body i).record? with
  | none => none
  | some r => some ⟨C.branch m i r.tag ν σ, ⟨m, m.property, rfl⟩, r.label, r.single, e⟩

def checked {ns ps ls Γ e t} (u : Term w.frag Γ t) (cs : List (Premise w.frag ps))
    (rule : Step P w.frame ns ps ls Γ e t u cs)
    (children : ∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase) :
    Checked w ns ps ls Γ e t :=
  Checked.adaptStep u cs C.rules (C.component.rules.2.2.2 _ _ _ _ _ _ _ _ _ rule) children

end Runtime
end Silmaril.Logic.Lem.Datatype.Adapter
