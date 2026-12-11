module

import all Silmaril.Logic.Lem.Library.Collections.Installation.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter

/-! # Reading the actual collection transition under both library policies -/

namespace Silmaril.Logic.Lem.Library.Collections.Installation.Tests
open Core Elaboration CrossTarget.Scheduled
open scoped Shallow

private def supply : Supply .unit
  | .union => some fun (_ : TyEnv 1) x _ => x
  | .inter => some fun (_ : TyEnv 1) _ y => y
  | _ => none

private def policy := (rules supply .hol).union (Classes.Adapter.rules .hol) rfl
private def w := World.start policy .unit
private def inc : Component (rules supply .hol) policy .unit :=
  Component.left (a := rules supply .hol) (b := Classes.Adapter.rules .hol) rfl
private def cls : Component (Classes.Adapter.rules .hol) policy .unit :=
  Component.right (a := rules supply .hol) (b := Classes.Adapter.rules .hol) rfl
attribute [local instance] TypeModel.unit
private def leftBody := (body supply .union rfl).map (here inc (w := w) rfl rfl).hom
private def rightBody := (body supply .inter rfl).map (here inc (w := w) rfl rfl).hom
private def note := Classes.Adapter.Note.definition Op.union.slot.key Op.union.profile
private def step (b : Body w.frag Op.union.profile.lower) (n : Classes.Adapter.Note) :=
  let v := w.extend Op.union.slot.key _ b
  (Extension.add w Op.union.slot.key _ b rfl).comp (.note v (cls.note (w := v) rfl n))

-- The two inputs have the same scheme.
set_option maxRecDepth 65536
example : (added? cls rfl .union leftBody (step leftBody note)).isSome := by decide +kernel
example : (added? cls rfl .union leftBody (step rightBody note)).isNone := by decide +kernel
example : (added? cls rfl .union leftBody
    (step leftBody (.typeOnly Op.union.slot.key Op.union.profile))).isNone := by decide +kernel
example : (added? cls rfl .union leftBody ((step leftBody note).comp (.id _))).isNone := by decide +kernel

-- The named requirements of Map.toSet collapse to the same
-- three Boolean dictionary types in either order.
private def reversed : Classes.Qualified := {Op.graph.profile with needs := Op.graph.profile.needs.reverse}

example : reversed.lower = Op.graph.profile.lower := by decide +kernel
example : (posted? cls (w := w) rfl (cls.note (w := w) rfl (.definition Op.graph.slot.key reversed))
    (.definition Op.graph.slot.key Op.graph.profile)).isNone := by decide +kernel

-- Source signatures from the pinned Lem library (NOTICES/Lem/LICENSE).
private def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
    class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering end
    class (Eq 'a)
      val (=) [`isEqual`] : 'a -> 'a -> bool
      val (<>) [`isInequal`] : 'a -> 'a -> bool
    end",
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "set.lem" => "open import Basic_classes Maybe
    val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool
    val emptyBy : forall 'a. ('a -> 'a -> ordering) -> set 'a
    val findMin : forall 'a. SetType 'a, Eq 'a => set 'a -> maybe 'a",
  "map.lem" => "open import Basic_classes Set
    type map 'k 'v
    class (MapKeyType 'a) val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering end
    val toSet : forall 'k 'v. MapKeyType 'k, SetType 'k, SetType 'v => map 'k 'v -> set ('k * 'v)",
  "set_extra.lem" => "open import Set
    val toOrderedListBy : forall 'a. ('a -> 'a -> bool) -> set 'a -> list 'a"]

noncomputable section
open Indreln.Source.Comparison (Setup)
open Reconstruction.Whole (Bundle)

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def plan (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa)))
    (by cases isa <;> decide +kernel)).val

attribute [local irreducible] plan

private def arb : Ordered.Arbitrary := fun _ _ _ => []
private def setup : (isa : Bool) → Setup (target isa)
  | false => .overOrdered (plan false) arb (Lists.Unfoldr.adapter .hol (plan false).groups (fun _ _ _ _ => [])) rfl
  | true => .combined (plan true) (Lists.Unfoldr.adapter .isabelle (plan true).groups (fun _ _ _ _ => [])) rfl

private def testLink (isa : Bool) :=
  files.link (setup isa).rules (setup isa).prepared.types (setup isa).hooks (by cases isa <;> lem_rfl)

private def core (isa : Bool) := standard (setup isa).prepared (setup isa).incl
private def both : (isa : Bool) → Bundle (some (setup isa).rules) (setup isa).prepared.types
  | true => core true
  | false => (core false).union (ordered (plan false) arb
      (Component.right (a := Lists.Unfoldr.rules .hol) (b := Ordered.policy (plan false) arb) rfl))

private def accepted (isa : Bool) (B : Bundle (some (setup isa).rules) (setup isa).prepared.types) :=
  let b := (testLink isa).development
  (sites b.files).filterMap fun z => do
    let .spec x .. := z.decl.val | none
    let hr := z.through.rules_eq.symm.trans b.files.extension.rules_eq
    let hd := z.through.types_eq.symm.trans b.files.extension.types_eq
    return (z.scope.key x.val, (B.install hr hd z.install).isSome)

example (isa : Bool) : ((accepted isa (both isa)).map Prod.snd) = List.replicate 5 true := by
  cases isa <;> lem_rfl

example : ((accepted false (core false)).filterMap fun (k, ok) => if ok then none else some k) =
    [Op.ordered.slot.key] := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Installation.Tests
