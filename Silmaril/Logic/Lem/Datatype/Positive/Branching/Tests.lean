module

import Silmaril.Logic.Lem.Datatype.Positive.Branching.Thms
import Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite.Thms
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Example
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Finite overlap and controls for strictly positive powers -/

namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Tests
open Core Shallow
set_option maxRecDepth 30000

private def decls {ss} (p : Parsed ss) := (p.val.flatMap Source.typeGroups).head?.getD []

private def four := decls (lem_files% ["four.lem" =>
  "type tree = Leaf | Fork of ((bool * bool) -> tree)"])
private def a := (success (elaborate ["Four"] .initial four) (by lem_rfl)).val
private def checked := (success (Indexed.elaborateUsing (fun _ => none) ["Four"] .initial four) (by lem_rfl)).val
private def b := checked.val

private def q (i : a.schema.header.Index) : Indexed.Instance (b.schema.heads i) :=
  (Adapter.anchor, fun _ => ⟨Bool, false⟩)
private def δ : TyEnv a.schema.header.params := fun _ => ⟨Bool, false⟩

set_option maxHeartbeats 1800000 in
private def alignment (I J : TypeModel) :
    Finite.Alignment a.schema.labels (a.schema.header.values I Adapter.anchor δ) b.labels J q where
  tag := Core.consArg (Equiv.refl _) (fun j => j.elim0)
  slot := Core.consArg (Core.consArg (Equiv.refl _) (Core.consArg (Equiv.refl _) (fun j => j.elim0))) (fun j => j.elim0)
  field := by
    refine Fin.cases ?_ (fun i => i.elim0)
    refine Fin.cases (fun j => (show Fin 0 from j).elim0) (Fin.cases ?_ (fun i => i.elim0))
    refine Fin.cases ?_ (fun i => i.elim0)
    exact .power ((Indexed.Input.prod .bool .bool).equiv I Adapter.anchor δ) (.member _)

@[instance_reducible] private def I := a.schema.labels.install .unit a.checked
@[instance_reducible] private def J := b.labels.install .unit b.checked

/-- Both carriers exist. Only the input and recursive slot layouts were compared. -/
private theorem compatible (i : a.schema.header.Index) :
    Nonempty (@Val _ I δ (a.schema.header.self Adapter.anchor i) ≃
      @Val _ J (q i).2 (Indexed.Labels.self (b.schema.heads i) (q i).1)) :=
  ⟨(alignment I J).carrier (a.schema.labels.realizes .unit a.checked)
    (b.labels.realizes .unit b.checked (checked.property .unit (by intro c w e; cases e))) i⟩

private def accepts {ss} (p : Parsed ss) (E : Source.Env := .initial) :=
  (elaborate ["Test"] E (decls p)).toOption.isSome

example : Infinite (List Bool) := inferInstance

example : accepts (lem_files% ["test.lem" =>
  "type t 'a = Grow of (nat -> list ('a * u 'a)) and u 'a = Back of ('a -> t 'a)"]) := by lem_rfl

private def sets := Source.Env.initial.external [] "set" ⟨[.ty], ["a"], []⟩

example : accepts (lem_files% ["test.lem" =>
  "type t 'a = End | Step of (set 'a -> t 'a)"]) sets := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a = End | Step of set ('a * t 'a)"]) sets = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t = End | Step of (set t -> t)"]) sets = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t = End | Step of (t -> bool)"]) = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t = End | Step of ((t -> bool) -> t)"]) = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a = Step of ('a -> t 'a)"]) = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a = End | Step of (nat -> t (list 'a))"]) = false := by lem_rfl

/-- Same constructor names and recipe, different argument type. -/
private def changed := lem_files% ["canopy.lem" =>
  "type tree 'a = Leaf | Fork of ('a * tree 'a)"]

example : (elaborate ["Canopy"] .initial (decls changed)).toOption.isSome := by lem_rfl

example (hol : Bool) :
    (Elaboration.linkFilesWith _ _ (Example.plan.withPatterns (Example.target hol)).hooks changed.val).toOption.isNone := by
  cases hol <;> lem_rfl

private theorem occurrence : Elaboration.InSources Example.src.val ["Canopy"] (.types Example.decls) :=
  ⟨_, .head _, "Canopy", by lem_rfl, .head⟩

example (hol : Bool) :
    ∃ s l p w, s.path = ["Canopy"] ∧ p.valid s ∧ Example.plan.Declaration w s
      ⟨l, .types Example.decls⟩ p (Example.linked hol).development.world.frame :=
  Prepared.declaredIn (Example.linked hol).development occurrence

run_elab do
  for name in [``seed_iff, ``Labels.check_iff, ``Labels.realizes, ``Labels.Realizes.apply_field,
      ``Labels.Realizes.inductionOn, ``Labels.Realizes.fold_eq, ``Labels.Realizes.fold_unique,
      ``elaborate, ``Schema.ext, ``Prepared.declaredIn, ``Prepared.realized, ``Finite.Alignment.bijective,
      ``Finite.Alignment.map_make, ``Finite.Alignment.map_test, ``Finite.Alignment.map_select, ``compatible,
      ``Example.read_eq, ``Example.whole, ``Example.inHOL4, ``Example.inIsabelle] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Tests
