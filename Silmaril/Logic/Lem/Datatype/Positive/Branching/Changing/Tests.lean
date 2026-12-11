module

import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.HistoryTests
import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Thms
import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed.Thms
import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite.Thms
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Example
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Example
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Stable, changing and rejected recursive applications -/

namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Tests
open Core Shallow
set_option maxRecDepth 60000

private def decls {ss} (p : Parsed ss) := (p.val.flatMap Source.typeGroups).head?.getD []

/-- Canopy's original source formation lifts with its group and constructor types intact. -/
private def canopy := Fixed.batch Branching.Example.batch

private theorem regular_agrees (q : At canopy.schema.header) (i : canopy.schema.header.Index) :
    Nonempty (SortAt Branching.Example.plan.types i q ≃ SortAt (prepare canopy .unit).types i q) :=
  ⟨Fixed.installed Branching.Example.batch.schema.labels Branching.Example.batch.checked .unit q i⟩

/-- Obtain both layouts independently from the same parsed declaration.
Align only the headers, tag counts, arities, domain and child assignment. -/
private def finite := decls (lem_files% ["two.lem" =>
  "type tree 'a = End | Fork of (bool -> tree (list 'a))"])
private def a := (success (elaborate ["Two"] .initial finite) (by lem_rfl)).val
private def b := (success (Indexed.elaborateUsing (fun _ => none) ["Two"] .initial finite) (by lem_rfl)).val

private theorem one : (b.val.schema.heads (⟨0, by decide +kernel⟩)).arity = 1 := by lem_rfl
private theorem both : a.schema.header = b.val.schema.header := by lem_rfl
private def idAt : Finite.Instances b.val.schema.heads :=
  Core.consArg (fun q => q) (fun j => j.elim0)
private abbrev pack (H : Header) := Σ G : Group H, Labels G indexed × G.Checked

private def after : pack b.val.schema.header :=
  cast (congrArg pack both) ⟨a.schema.group, a.schema.labels, a.checked⟩

private theorem counts : ∀ i, (after.1.body i).count = (b.val.schema.group.body i).count := by decide +kernel
private theorem lengths : ∀ i c, (after.1.layout i c).arity =
    (b.val.schema.group.layout i (finCongr (counts i) c)).arity := by decide +kernel
private theorem pos : ∀ i c (j : after.1.Slot i c), i.val = 0 ∧ c.val = 1 ∧ j.val = 0 := by decide +kernel
private abbrev H := b.val.schema.header
private def zero : H.Index := ⟨0, by decide +kernel⟩
private def fork : after.1.Tag zero := ⟨1, by decide +kernel⟩
private def child : after.1.Slot zero fork := ⟨0, by decide +kernel⟩

attribute [local irreducible] after b
private def left (I : TypeModel) (q : At H) : HOL.Pointed × At H :=
  cast (by lem_rfl) (contexts after.2.1 I zero fork child q)
private def right (J : TypeModel) (q : At H) : Indexed.Instance (b.val.schema.heads zero) :=
  cast (by lem_rfl) ((b.val.schema.labels.slot zero (finCongr (counts zero) fork)
    (finCongr (lengths zero fork) child)).context J (idAt zero q))
private theorem at_eq (I J : TypeModel) (q : At H) :
    idAt zero (left I q).2 = right J q := by
  refine Prod.ext ?_ ?_
  · funext j; exact (Fin.cast (by lem_rfl) j : Fin 0).elim0
  · funext j
    obtain ⟨j, hj⟩ := j
    have eq := Nat.lt_one_iff.mp (lt_of_lt_of_eq hj one)
    subst j; lem_rfl

attribute [local irreducible] left right
private noncomputable def test (I J : TypeModel) (q : At H) :
    Finite.Match idAt (.power ⟨.bool, trivial⟩ (.member zero)) ((left I q).1, (left I q).2)
      (.power .bool (.member zero)) (right J q) :=
  at_eq I J q ▸ Finite.Match.power (f := idAt) (d := ⟨.bool, trivial⟩) (w := (left I q).1) (b := .bool)
    (Equiv.cast (by lem_rfl)) (.member zero (left I q).2)

private noncomputable def alignment (I J : TypeModel) :
    Finite.Alignment after.2.1 (contexts after.2.1 I) b.val.schema.labels J idAt where
  tag i := finCongr (counts i)
  slot i c := finCongr (lengths i c)
  arg i q c j := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨c, hc⟩ := c
    obtain ⟨j, hj⟩ := j
    obtain ⟨rfl, rfl, rfl⟩ := pos ⟨i, hi⟩ ⟨c, hc⟩ ⟨j, hj⟩
    exact cast (by lem_rfl) (test I J q)

@[instance_reducible] private def I := install after.2.1 .unit after.2.2
@[instance_reducible] private def J := b.val.schema.labels.install .unit b.val.checked

private theorem compatible (i : b.val.schema.header.Index) (q : At b.val.schema.header) :
    Nonempty (SortAt I i q ≃ @Val _ J (idAt i q).2 (Indexed.Labels.self (b.val.schema.heads i) (idAt i q).1)) :=
  ⟨(alignment I J).carrier (realizes after.2.1 .unit after.2.2)
    (b.val.schema.labels.realizes .unit b.val.checked (b.property .unit (by intro c w e; cases e))) i q⟩

/-- Coincidence of the two recursive widths at zero cannot certify a schema. -/
private def widths (v : Bool) := if v then
  decls (lem_files% ["w.lem" => "type t 'a ''n = End | Grow of ('a -> t (list 'a) ''n)"])
  else decls (lem_files% ["w.lem" => "type t 'a ''n = End | Grow of ('a -> t (list 'a) 0)"])

private def w (v : Bool) := (success (elaborate ["W"] .initial (widths v)) (by cases v <;> lem_rfl)).val.schema

private def requested (v : Bool) (n : Nat) : Option (List Nat) := do
  let ⟨_, _, t⟩ ← ((templates (w v).labels).flatten.flatten).head?
  let .arr _ (.named _ ns _) := t.erase (fun _ => n) | none
  return List.ofFn ns

example (v : Bool) : requested v 0 = some [0] := by cases v <;> lem_rfl
example : requested false 1 = some [0] ∧ requested true 1 = some [1] := by constructor <;> lem_rfl
example : w false ≠ w true := by exact of_decide_eq_false (by lem_rfl)

private def accepts {ss} (p : Parsed ss) (E : Source.Env := .initial) :=
  (elaborate ["Test"] E (decls p)).toOption.isSome

example : accepts (lem_files% ["test.lem" =>
  "type t 'a 'b = Grow of ('b -> u 'b (list 'a)) and u 'a 'b = End | Back of list ('a * t 'b 'a)"]) := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a ''n = End | Step of ('a -> t (list 'a) 3)"]) := by lem_rfl

private def sets := Source.Env.initial.external [] "set" ⟨[.ty], ["a"], []⟩

example : accepts (lem_files% ["test.lem" =>
  "type t 'a = End | Step of (set (t 'a) -> t (list 'a))"]) sets = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a = End | Step of ('a -> set (t (list 'a)))"]) sets = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a = End | Step of ('a -> t (t 'a))"]) = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a = End | Step of ((t 'a -> bool) -> t (list 'a))"]) = false := by lem_rfl
example : accepts (lem_files% ["test.lem" =>
  "type t 'a = Step of ('a -> t (list 'a))"]) = false := by lem_rfl

/-- A different child substitution is valid in isolation. It cannot
use the same supplied model, even though the recipe is identical. -/
private def changed := lem_files% ["spire.lem" => "type tree 'a = End | Grow of ('a -> tree 'a)"]

example : (elaborate ["Spire"] .initial (decls changed)).toOption.isSome := by lem_rfl
example (hol : Bool) :
    (Elaboration.linkFilesWith _ _ (Example.plan.withPatterns (Example.target hol)).hooks changed.val).toOption.isNone := by
  cases hol <;> lem_rfl

/-- In a second checked schema, a domain can itself be an instance of the first group. -/
private def later := decls (lem_files% ["next.lem" =>
  "type t 'a = Leaf | Fork of (Spire.tree 'a -> t (list 'a))"])
private def second := (success (elaborate ["Next"] Example.batch.remember later) (by lem_rfl)).val

set_option maxHeartbeats 600000 in
private theorem together :
    let D := (prepare second Example.plan.types).types
    Example.batch.schema.labels.Realizes D ∧ second.schema.labels.Realizes D :=
  joint Example.batch.schema.labels .unit Example.batch.checked second.schema.labels second.checked (by decide +kernel) (by decide +kernel)

open Elaboration Reconstruction.Whole

example {U : Profiles} {n : Nat} {P : Prepared (described U) n} {t : Surface.Target} {fs}
    (b : DevelopmentWith (P.policy t) P.types fs)
    (ps : Set (GoalTree (P.alignment t) b.world)) (u : GoalTree (P.alignment t) b.world) :
    let S := Development.adapted b
    let rows := (fun x => x.claim.sentence) '' ps
    let truth := (∀ x ∈ ps, x.Holds (Development.runtime x.claim.origin) (Prepared.direct b x)) →
      u.Holds (Development.runtime u.claim.origin) (Prepared.direct b u)
    ((Development.hol.I.obj S).Entails (ToHOL.sentence '' rows) (ToHOL.sentence u.claim.sentence) ↔ truth) ∧
    (∀ V, ((Development.hol4 V).I.obj S).Entails (HOL4.FromLem.Family.sentence V '' rows)
      (HOL4.FromLem.Family.sentence V u.claim.sentence) ↔ truth) ∧
    ((Development.isabelle.I.obj S).Entails (ToIsabelle.translate '' rows)
      (ToIsabelle.translate u.claim.sentence) ↔ truth) :=
  let law := Prepared.entails_iff b u ps
  ⟨(Development.hol_entails _ _ _).symm.trans law, fun V => (Development.hol4_entails _ _ _ V).symm.trans law,
    (Development.isabelle_entails _ _ _).symm.trans law⟩

run_elab do
  for name in [``Tree.ext, ``Tree.equiv, ``schema_ext, ``joint, ``together, ``check_iff, ``realizes, ``apply_field, ``inductionOn, ``fold_eq, ``fold_unique,
      ``Fixed.map_make, ``Fixed.map_test, ``Fixed.map_select, ``Fixed.batch, ``regular_agrees,
      ``Finite.Alignment.bijective, ``Finite.Alignment.map_make, ``Finite.Alignment.map_test,
      ``Finite.Alignment.map_select, ``compatible, ``Prepared.declaredIn, ``Prepared.realized, ``Prepared.entails_iff,
      ``Example.read_eq, ``Example.whole] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Tests
