module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Install
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Library
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Checking all bodies before installing a mutual group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {w : World} {s : Scope}
  {d : Surface.DeclNode} {F : Fragment} {r : Elaboration.Rules}

namespace Layout
variable (x : Layout P t s d)

def publication : Publication where
  values := x.family.names
  schemeKeys := List.ofFn fun i =>
    (x.family.fn i, ⟨x.family.scheme i, TupleShape.ofClear _ (x.clear i)⟩)

abbrev Terms (F : Fragment) := (i : x.family.Id) → (c : x.family.G.Tag i) →
  Term F (x.rows.env i c).ctx (x.family.out i)

def code (b : x.Terms F) : Code F x.family :=
  fun i c => ⟨_, (x.rows.env i c).atSlot, b i c⟩

def premise (b : x.Terms F) (i : x.family.Id) (c : x.family.G.Tag i) : DeclPremise F :=
  let u := x.rows.env i c
  ⟨s.visible, [], u.locals, u.ctx, (x.rows.residual i c).val, x.family.out i, b i c⟩

def premises (b : x.Terms F) : List (DeclPremise F) :=
  (List.finRange _).flatMap fun i => List.ofFn (x.premise b i)

theorem all_iff (b : x.Terms w.frag) :
    (∀ q ∈ x.premises b, q.Lowered (w := w)) ↔ ∀ i c, (x.premise b i c).Lowered (w := w) := by
  simp [premises]
  exact ⟨fun z i c => z _ i c rfl, fun z _ i c eq => eq ▸ z i c⟩

def bodies (go : Recur w s.visible []) :
    Check {b : x.Terms w.frag // ∀ q ∈ x.premises b, q.Lowered (w := w)} := do
  let terms ← Datatype.Source.collect fun i : x.family.Id =>
    Datatype.Source.collect fun c : x.family.G.Tag i => do
      let u := x.rows.env i c
      let e := x.rows.residual i c
      requireType (ps := []) e.span (x.family.out i) (← go u.locals u.ctx e (some (x.family.out i)))
  return ⟨fun i c => (terms i c).term, (x.all_iff _).2 fun i c => (terms i c).lowers⟩

end Layout

/-- A proof for every residual expression belongs to the composed
policy. The conclusion characterizes the newly exported symbols by
equations on the original fields, with the actual linked map. -/
def Step (P : Datatype.Adapter.Prepared) (t : Surface.Target) (w : Elaboration.Frame)
    (s : Scope) (d : Surface.Decl) (pub : Publication) (v : Elaboration.Frame)
    (cs : List (DeclPremise w.frag)) : Prop :=
  ∃ (x : Layout P t s d.val) (b : x.Terms w.frag) (h : x.family.G.Realizes w.types),
    pub = x.publication ∧ cs = x.premises b ∧ x.family.Available s w ∧
    (∀ i, (x.family.member i).imported w) ∧ Mapping x.family w ∧ Nonempty (Exports w v s (x.code b) h)

def rules (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Elaboration.Rules where
  target := t
  declarationStep := Step P t

def group? (P : Datatype.Adapter.Prepared) (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) :
    Option (Layout P t s d) :=
  layout? P t s d <|> Split.layout? P t s d

/-- Replace only the designated implementation. The source derivation,
equations and all other primitive fields remain unchanged. -/
abbrev Implementation (P : Datatype.Adapter.Prepared) :=
  ∀ (w : World), w.rules.isSome → w.types = P.types → Scope → (a : Family) →
    (b : Code w.frag a) → (h : a.G.Realizes w.types) → {M // M = b.runtime h}

/-- Allow a policy to inspect the typed residuals before publication.
All policies use the same source planner, child checker and public batch. -/
abbrev Approve (P : Datatype.Adapter.Prepared) (t : Surface.Target) (r : Elaboration.Rules) :=
  ∀ (w : World), w.rules = some r → w.types = P.types → ∀ (s : Scope) (d : Surface.Decl)
    (x : Layout P t s d.val) (b : x.Terms w.frag) (h : x.family.G.Realizes w.types)
    (free : x.family.Available s w.frame), (∀ i, (x.family.member i).imported w.frame) →
    Mapping x.family w.frame → Recur w s.visible [] →
    Check (PLift (r.declarationStep w.frame s d x.publication
      (w.install ((x.code b).batch h free)).frame (x.premises b)))

def hooksUsing (P : Datatype.Adapter.Prepared) (approve : Approve P t r)
    (impl : Implementation P := fun _ _ _ _ _ b h => ⟨b.runtime h, rfl⟩) : Hooks (some r) P.types where
  propose w _ _ ns e := Split.wrapper? P ns e <|> Split.labeled? w ns e
  plan target s d := (group? P target s d.val).map fun x => .ok x.publication
  installStep w hr hd s d pub go := (group? P t s d.val).map fun (x : Layout P t s d.val) => do
    if ok : pub = x.publication ∧ x.family.Available s w.frame ∧ ∀ i, (x.family.member i).imported w.frame then
      let on : w.rules.isSome := by simp [hr]
      let some lib := mapping? x.family w on | reject d.span "cannot certify the linked List.map"
      match x.bodies (go []) with
      | .error e => .error e
      | .ok ⟨b, lowered⟩ =>
        have h : x.family.G.Realizes w.types := hd.symm ▸ x.realizes P
        let M := impl w on hd s x.family (x.code b) h
        let batch := { (x.code b).batch h ok.2.1 with implementation := M.val, correct := M.property }
        have eq : batch = (x.code b).batch h ok.2.1 := by
          unfold batch; simp only [M.property]; rfl
        let f := Extension.install w batch on
        match approve w hr hd s d x b h ok.2.1 ok.2.2 lib.down (go []) with
        | .error e => .error e
        | .ok proof =>
          have checked : r.declarationStep w.frame s d pub (w.install batch).frame (x.premises b) :=
            eq.symm ▸ (ok.1.symm ▸ proof.down)
          return Installation.step f hr (x.premises b) checked lowered
    else reject d.span "conflicting traversal or constructor imports"

def hooksWith (P : Datatype.Adapter.Prepared) (impl : Implementation P)
    (inc : Component (rules P t) r P.types) : Hooks (some r) P.types :=
  hooksUsing P (t := t) (impl := impl) fun _ _ _ _ _ x b h free imp lib _ =>
    .ok ⟨inc.declarationStep _ _ _ _ _ _ ⟨x, b, h, rfl, rfl, free, imp, lib, ⟨(x.code b).exports h free⟩⟩⟩

def hooks (P : Datatype.Adapter.Prepared) (inc : Component (rules P t) r P.types) : Hooks (some r) P.types :=
  hooksWith P (fun _ _ _ _ _ b h => ⟨b.runtime h, rfl⟩) inc

def extend (q : Standard.Prepared t) (eq : t = r.target) (base : Adapter r q.types) :
    Adapter ((rules q.groups t).union r eq) q.types :=
  fun _ inc =>
    (hooks q.groups ((Component.left (a := rules q.groups t) eq).trans inc)).orElse
      (base _ ((Component.right (a := rules q.groups t) eq).trans inc))

def adapter (q : Standard.Prepared t) : Adapter ((rules q.groups t).union q.rules rfl) q.types :=
  extend q rfl q.adapter

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
