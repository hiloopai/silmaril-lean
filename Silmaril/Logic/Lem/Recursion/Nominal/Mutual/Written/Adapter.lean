module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Capture

/-! # Requiring original source trees at nominal installation sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration Reconstruction.Expression
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}

/-- The same residuals, imports and public symbols as in Mutual.Step. -/
def Step (want : Elaboration.Key → Bool) (P : Datatype.Adapter.Prepared) (t : Surface.Target) (w : Elaboration.Frame)
    (s : Scope) (d : Surface.Decl) (pub : Publication) (v : Elaboration.Frame)
    (cs : List (DeclPremise w.frag)) : Prop :=
  ∃ (x : Layout P t s d.val) (b : x.Terms w.frag) (h : x.family.G.Realizes w.types),
    pub = x.publication ∧ cs = x.premises b ∧ x.family.Available s w ∧
    (∀ i, (x.family.member i).imported w) ∧ Mapping x.family w ∧ Nonempty (Exports w v s (x.code b) h) ∧
    ((pub.values.map s.key).any want → Nonempty (Capture x w b))

def rules (P : Datatype.Adapter.Prepared) (t : Surface.Target) (want : Elaboration.Key → Bool := fun _ => true) : Elaboration.Rules where
  target := t
  declarationStep := Step want P t

theorem owns {want} : Mutual.Owns P (rules P t want) := by
  intro _ _ _ _ _ _ _ _
  exact ⟨id, fun _ ⟨x,b,h,pub,cs,free,im,mp,ex,_⟩ => ⟨x,b,h,pub,cs,free,im,mp,ex⟩⟩

variable {r : Elaboration.Rules} (p : Standard.Prepared t)

def checkRows (std : Component p.rules r p.types) (w : World) (hr : w.rules = some r) (hd : w.types = p.types)
    (x : Layout p.groups t s d) (b : x.Terms w.frag) (go : Recur w s.visible []) :
    Option (Capture x w.frame b) :=
  let scope : ScopeData w := ⟨t, p, r, std, hr, hd⟩
  have on : w.rules.isSome := by simp [hr]
  match mapSlot? x.family w on with
  | none => none
  | some m =>
    match read? x b m.val (scope.code s.visible) (scope.ready s.visible) (scope.propose s.visible go).step with
    | none => none
    | some c =>
      match boundaries? x.rows c.trees with
      | none => none
      | some h => some (.read w scope ⟨rfl, rfl⟩ b m.val m.property c h.down)

/-- The ordinary planner, constructor checks, residual lowering and
installation are unchanged. Failure of readback is a defining-site error. -/
def hooks {want} (inc : Component (rules p.groups t want) r p.types) (std : Component p.rules r p.types) :
    Hooks (some r) p.types :=
  hooksUsing p.groups (t := t) fun w hr hd s d x b h free imp lib go => do
    let requested := (x.publication.values.map s.key).any want
    let checked : PLift (requested → Nonempty (Capture x w.frame b)) ←
      if active : requested then
        match checkRows p std w hr hd x b go with
        | none => reject d.span "cannot read the original recursive RHS"
        | some v => pure ⟨fun _ => ⟨v⟩⟩
      else pure ⟨fun bad => (active bad).elim⟩
    return ⟨inc.declarationStep _ _ _ _ _ _
      ⟨x, b, h, rfl, rfl, free, imp, lib, ⟨(x.code b).exports h free⟩, checked.down⟩⟩

/-- Requesting any one public member requires every equation in its group.
All other groups still have the full Mutual.Step check. -/
def adapterFor (want : Elaboration.Key → Bool) : Adapter ((rules p.groups t want).union p.rules rfl) p.types :=
  fun _ inc =>
    let std := (Component.right (a := rules p.groups t want) (b := p.rules) rfl).trans inc
    (hooks p ((Component.left (a := rules p.groups t want) (b := p.rules) rfl).trans inc) std).orElse (p.adapter _ std)

def adapter : Adapter ((rules p.groups t).union p.rules rfl) p.types := adapterFor p (fun _ => true)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
