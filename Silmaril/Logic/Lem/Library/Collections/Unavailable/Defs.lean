module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Defs

/-! # Unbound comparison specifications on the two prover targets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Unavailable
open Core Elaboration

/-- In the pinned catalogue these are the 24 comparison-parameterized
specifications without a prover equation or printer. A class constraint,
an ordinary definition or a printer (even ARB) rules out this policy. -/
def eligible (t : Surface.Target) (o : Op) : Bool :=
  o.external t && o.slot.profile.needs.isEmpty && (printer? t o.slot.key).isNone

def site (o : Op) : Publication := {metadata := ["unavailable " ++ o.slot.name]}

/-- Require the same scoped type as an import. The empty class inventory
suffices because the declaration must be unconstrained. Also reject a
visible homonym so it cannot silently stand in for the missing value. -/
inductive Records (t : Surface.Target) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Prop where
  | spec {x ty} (o : Op) : eligible t o = true → Origin t s {} o (.spec x none ty) →
      w.lookup o.slot.key = none → s.visible.values.lookup x.val = none → Lists.free s (site o) = true →
      Records t w s (.spec x none ty) (site o)

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := Records t w s d.val p ∧ v = w

variable {D : TypeModel} {t : Surface.Target} {r : Rules}

/-- Skip explicit typed imports, which the normal collection installer
checks and publishes. Never intercept a let or a representation. -/
def candidate (lib : Supply D) (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) : Option Op := do
  let .spec x .. := d | none
  let o ← external? t (s.key x.val)
  guard (eligible t o && (lib o).isNone)
  return o

def install (inc : (rules t).Included r) (w : World) (hr : w.rules = some r)
    (s : Scope) (d : Surface.Decl) (p : Publication) (o : Op) : Check (Installation w s d p) :=
  match d with
  | ⟨span, .spec x none ty⟩ =>
    (checkSource t s {} o ⟨span, .spec x none ty⟩).bind fun source =>
    match fresh : w.lookup o.slot.key with
    | some _ => reject span "duplicate unavailable collection key"
    | none =>
      if ok : eligible t o = true ∧ s.visible.values.lookup x.val = none ∧
          Lists.free s (site o) = true ∧ p = site o then
        have law : Records t w.frame s (.spec x none ty) p :=
          ok.2.2.2.symm ▸ .spec o ok.1 source.down fresh ok.2.1 ok.2.2.1
        .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _ ⟨law, rfl⟩⟩
      else reject span "invalid, shadowed or duplicate unavailable collection specification"
  | d => reject d.span "expected an unaliased collection specification"

def adapter (t : Surface.Target) (D : TypeModel) (lib : Supply D := fun _ => none) :
    Elaboration.Adapter (rules t) D := fun _ i => {
  plan _ s d :=
    if ((inactiveBindings d.val).getD []).any (fun name =>
        (external? t (s.key name)).any fun o => eligible t o && !Lists.free s (site o)) then
      some (reject d.span "active definition conflicts with an unavailable collection specification")
    else (candidate lib t s d.val).map fun o => .ok (site o)
  install w hr _ s d p _ :=
    match candidate lib t s d.val with
    | some o => if site o == p then some (install i.rules w hr s d p o) else none
    | none => none }

end Silmaril.Logic.Lem.Library.Collections.Unavailable
