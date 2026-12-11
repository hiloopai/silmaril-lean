module

import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Thms
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Comparing quantified Num and Set claims in two linked runtimes -/

namespace Silmaril.Logic.Lem.CrossTarget.Compound.Tests
open scoped Shallow
open Core Elaboration
set_option maxRecDepth 32768

noncomputable section

private def linked {ss : Sources} (f : Shallow.Parsed ss) (t : Surface.Target)
    (ok : (Standard.linkFiles t f.val (profile := Standard.mathematical t)).toOption.isSome) :
    {d // Standard.linkSources t ss (profile := Standard.mathematical t) = .ok d} :=
  let b := Shallow.success _ ok
  ⟨⟨b.val.1, f.val, f.property, b.val.2⟩, Standard.linkSources_of_files f.property b.property⟩

private def assemble {ss : Sources} (f : Shallow.Parsed ss)
    (h : (Standard.linkFiles .hol f.val (profile := Standard.mathematical .hol)).toOption.isSome)
    (i : (Standard.linkFiles .isabelle f.val (profile := Standard.mathematical .isabelle)).toOption.isSome)
    (ok : (compare (linked f .hol h).val (linked f .isabelle i).val true).toOption.isSome) :
    {b // linkSources ss true (profile := Standard.mathematical) = .ok b} :=
  let b := Linked.mk _ _ (Shallow.success _ ok).val.down
  ⟨b, (linkSources_iff b (profile := Standard.mathematical)).mpr
    ⟨(linked f .hol h).property, (linked f .isabelle i).property⟩⟩

namespace Num

-- Prover declarations from Num with a local claim.
private def files := lem_files% ["num.lem" => "
val natLess : nat -> nat -> bool
declare hol target_rep function natLess = infix `<`
declare isabelle target_rep function natLess = infix `<`
val natDiv : nat -> nat -> nat
declare hol target_rep function natDiv = infix `DIV`
declare isabelle target_rep function natDiv = infix `div`
let divide x y = natDiv x y
lemma nested : (forall x. natLess (divide x x) x)"]

private def result := assemble files (by lem_rfl) (by lem_rfl) (by lem_rfl)
private def b := result.val
private theorem layouts : b.hol.prepared.layouts = b.isa.prepared.layouts := by lem_rfl
private theorem types : (world b.hol).types = (world b.isa).types := b.types_eq result.property layouts
private theorem prepared : b.hol.prepared.types = b.isa.prepared.types := (b.preparation result.property layouts).1
private theorem reals : b.hol.prepared.reals?.isSome = b.isa.prepared.reals?.isSome := by lem_rfl
attribute [local irreducible] b

private def op (name : String) := number? b.hol b.isa prepared reals ["Num", name]
private def less := ((op "natLess").get (by lem_rfl)).val
private def div := ((op "natDiv").get (by lem_rfl)).val
private def prim := basis b types
-- The statement is false at one. Agreement alone does not imply validity.
private def keep := [["Num", "natLess"], ["Num", "natDiv"]]
private def check (passes : Nat) (keys : List Key := []) :=
  named? b types (less :: div :: prim) ["Num", "nested"] passes keys
private def claim := (check 1 keep).get (by lem_rfl)
attribute [local irreducible] claim
private theorem both : claim.hol.Holds ↔ claim.isa.Holds := claim.aligned.holds_iff
example : (check 0).isNone := by lem_rfl
example : (check 1).isNone := by lem_rfl
example : (named? b types (less :: prim) ["Num", "nested"] 1 keep).isNone := by lem_rfl
example : (op "natMod").isNone := by lem_rfl
example : (op "realSqrt").isNone := by lem_rfl

end Num

namespace Sets

-- Original subset declaration and law, with the relevant class header
-- and printers (Lem 3802cb04, library/set.lem and basic_classes.lem).
private def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val isSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
declare hol      target_rep function isSubsetOf = infix `SUBSET`
declare isabelle target_rep function isSubsetOf = infix `\\<subseteq>`
lemma isSubsetOf_refl: (forall s. isSubsetOf s s)"]

private def result := assemble files (by lem_rfl) (by lem_rfl) (by lem_rfl)
private def b := result.val
private theorem layouts : b.hol.prepared.layouts = b.isa.prepared.layouts := by lem_rfl
private theorem types : (world b.hol).types = (world b.isa).types := b.types_eq result.property layouts
private def op := (collection? b result.property layouts .subset).get (by lem_rfl)
attribute [local irreducible] b
private def claim := (named? b types (op.val :: basis b types) ["Set", "isSubsetOf_refl"]).get (by lem_rfl)
attribute [local irreducible] claim
private theorem both : claim.hol.Holds ↔ claim.isa.Holds := claim.aligned.holds_iff
example : (named? b types (basis b types) ["Set", "isSubsetOf_refl"]).isNone := by lem_rfl

end Sets

example {ss m} (d : Linked ss m) (ok : linkSources ss m (profile := Standard.mathematical) = .ok d)
    (ls : d.hol.prepared.layouts = d.isa.prepared.layouts) :
    (collection? d ok ls .mapUnion).isNone ∧ (collection? d ok ls .ordered).isNone := ⟨rfl, rfl⟩

run_elab do
  for name in [``Num.both, ``Sets.both, ``number?_iff, ``collection?_iff, ``scalar, ``structural?] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end
end Silmaril.Logic.Lem.CrossTarget.Compound.Tests
