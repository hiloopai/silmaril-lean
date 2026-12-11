module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Nested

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
  match ctorKey ns p >>= P.lookupCtor rfl with
  | none => false
  | some ⟨g,i,_⟩ => (g.law.head i).numArity != 0

def Prepared.rules (P : Prepared) (target : Surface.Target) : Rules where
  target
  builtins := P.builtins
  typeBindings := P.mixedBuiltins
  basis := scopedBasis P.nested
  declaration := Declaration P
  step := Step P
  reserved ns e := match e with | .ident p => P.sized ns p | _ => false

def Interpretation.ctorFamily {H G D} (h : @Interpretation H G D)
    (i : H.Index) (c : G.Tag i) : Numeric.Family h.fragment :=
  match h with
  | .regular _ => G.ctorFamily i c
  | .indexed (L := L) _ => L.ctorFamily i c

/-- Pass the component's inclusion in the current runtime. This works
unchanged in nested scopes and in a continuation from typed imports. -/
def Prepared.resolver (P : Prepared) {D : TypeModel} {F : Fragment} {M : @Model D F}
    [@Pattern.Observations D] {n : Nat} (ns : Namespace)
    (f : Pattern.Includes M (basis D).reference)
    (R : Pattern.Resolver M n) (hd : D = P.types := by rfl) : Pattern.Resolver M n :=
  let ops := fun (g : Active P D) => includeThrough f g.law.inclusion
  { R with
    head? p := match ctorKey ns p >>= P.lookupCtor hd with
      | none => R.head? p
      | some ⟨g,i,c⟩ => some ⟨(g.group.layout i c).arity, fun t => do
        let a ← arguments? (g.law.head i) t
        let b := g.focus i c a.sizes a.args
        let v : Pattern.Constructor M b.self :=
          if hz : (g.group.layout i c).arity = 0 then .constant (b.constant (ops g) hz)
          else .applied ((g.group.layout i c).arity - 1) _ _ (b.view (ops g) hz)
        return a.subst_eq ▸ v⟩
    member? p t := match fieldKey ns p >>= P.lookupField hd with
      | none => R.member? p t
      | some ⟨g,id⟩ => do
        let a ← arguments? (g.law.head id.index) t
        let b := g.focus id.index id.record.tag a.sizes a.args
        let m : Pattern.Member M b.self := {
          key := g.header.modulePath ++ [id.record.label id.slot]
          type := b.arg id.slot
          field.get := b.useOp (ops g) (.get id.slot)
          field.select u := b.get (ops g) u id.slot
          field.law _ _ _ := rfl }
        return a.subst_eq ▸ m }

/-- Frame-indexed evidence for a pattern-linker Profile. -/
structure Views (P : Prepared) (v : Frame) where
  types : v.types = P.types
  includes : @Pattern.Includes v.types _ _ v.runtime (basis v.types).reference
  iterations : P.nested ≠ [] → @Pattern.Includes v.types _ _ v.runtime (Iterated.basis v.types).reference

/-- Resolve only visible canonical constructor keys. The head view
independently checks the full scrutinee type at each occurrence. -/
def Views.iterated? {P : Prepared} {v : Frame} (V : Views P v) (ns : Namespace)
    [@Pattern.Observations v.types] {n : Nat} (p : Surface.Path) :
    Option (@Pattern.Head v.types _ _ v.runtime n) :=
  letI := v.types
  if ne : P.nested ≠ [] then do
    let k ← ctorKey ns p
    P.nested.attach.findSome? fun g => do
      let a : Iterated := g.val
      let c ← (List.finRange a.family.layout.count).find? fun i => a.family.path ++ [a.names i] == k
      let h : a.family.Realizes v.types := V.types.symm ▸ P.realizesNested a g.property
      return Nested.Family.Realizes.head c (includeThrough (V.iterations ne) (Iterated.inclusion h))
  else none

def Views.extend {P : Prepared} {v : Frame} (V : Views P v) (ns : Namespace)
    [@Pattern.Observations v.types] {n : Nat}
    (R : @Pattern.Resolver v.types _ _ v.runtime n) : @Pattern.Resolver v.types _ _ v.runtime n :=
  letI := v.types
  P.resolver ns V.includes { R with head? p := V.iterated? ns p <|> R.head? p } V.types

def Prepared.views (P : Prepared) {t : Surface.Target} {r : Rules}
    (i : Component (P.rules t) r P.types) (w : World) (hr : w.rules = some r) (hd : w.types = P.types) :
    Views P w.frame :=
  let m : Component (P.rules t) r w.types := hd.symm ▸ i
  letI := w.types
  let f := m.includes hr rfl
  ⟨hd, includeThrough f (ordinaryOps P.nested _), fun ne => includeThrough f (iteratedOps P.nested _ ne)⟩

/-- The entire numeric scheme at a visible constructor, suitable for clients
which solve symbolic lengths before Core specialization. -/
def Prepared.family? (P : Prepared) {F : Fragment} {M : @Model P.types F}
    (ns : Namespace) (f : @Pattern.Includes P.types _ _ M (basis P.types).reference)
    (p : Surface.Path) : Option (Numeric.Family F) := do
  let _ := P.types
  let ⟨g, i, c⟩ ← ctorKey ns p >>= P.lookupCtor rfl
  let m := includeThrough f g.law.inclusion
  return (g.law.ctorFamily i c).map m.hom

/-- Evidence supplied by a component of the combined policy. -/
structure Runtime (P : Prepared) (w : World) where
  target : Surface.Target
  policy : Rules
  rules : w.rules = some policy
  types : w.types = P.types
  component : Component (P.rules target) policy w.types

namespace Runtime
variable {P : Prepared} {w : World} (C : Runtime P w) {n : Nat}

def use (b : Focus w.types n) : @Pattern.Includes w.types _ _ w.runtime b.law.model :=
  includeThrough (C.component.includes C.rules rfl) (includeThrough (ordinaryOps P.nested _) b.law.inclusion)

def branch (m : P.Member) (i : m.val.schema.header.Index) (c : m.val.schema.group.Tag i)
    (ν : Sizes m.val.schema.header.lengths) (σ : Fin m.val.schema.header.params → Ty n) :
    Branch w.types n :=
  ⟨_, _, C.types.symm ▸ P.realizes _ m.property, i, c, ν, σ⟩

def record (g : Active P w.types) (i : g.header.Index) (ν : Sizes (g.law.head i).numArity)
    (σ : Fin (g.law.head i).arity → Ty n) : Option (Record P w.types n) :=
  match e : (g.group.body i).record? with
  | none => none
  | some r => some ⟨g.focus i r.tag ν σ, g.valid, r.label, r.single, e⟩

def checked {ns ps ls Γ e t} (u : Term w.frag Γ t) (cs : List (Premise w.frag ps))
    (rule : Step P w.frame ns ps ls Γ e t u cs)
    (children : ∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase) :
    Checked w ns ps ls Γ e t :=
  Checked.adaptStep u cs C.rules (C.component.rules.2.2.2 _ _ _ _ _ _ _ _ _ rule) children

end Runtime
end Silmaril.Logic.Lem.Datatype.Adapter
