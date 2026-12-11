module

import all Silmaril.Logic.Lem.Library.Whole.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Thms
meta import Lean.Util.CollectAxioms

/-! # Mixed jobs under the two policies used for original library batches -/

namespace Silmaril.Logic.Lem.Library.Whole.Tests
open Elaboration Reconstruction.Whole.Supplement
open CrossTarget.Scheduled (SpecPolicy)
open Indreln.Source.Comparison (Setup)
open scoped Shallow

private def raw := lem_files% [
  "bool.lem" => "val not : bool -> bool let not x = match x with true -> false | false -> true end",
  "num.lem" => "val natDiv : nat -> nat -> nat",
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
val pairEqualBy : forall 'x 'y. ('x -> 'x -> bool) -> ('y -> 'y -> bool) -> ('x * 'y) -> ('x * 'y) -> bool",
  "function.lem" => "val ($) [`apply`] : forall 'a 'b. ('a -> 'b) -> ('a -> 'b)
let apply f = (fun x -> f x)
val ($>) [`rev_apply`] : forall 'a 'b. 'a -> ('a -> 'b) -> 'b
let rev_apply x f = f x",
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "function_extra.lem" => "open import Maybe val THE : forall 'a. ('a -> bool) -> maybe 'a",
  "client.lem" => "open import Bool Num
class (C 'a) val tag : 'a -> bool end
instance (C bool) let tag b = b end
let half x y = natDiv x y
assert negative : not (tag true)"]

noncomputable section
set_option maxRecDepth 65536

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def prepared (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) raw.val (profile := Standard.mathematical (target isa)))
    (by cases isa <;> decide +kernel)).val

attribute [local irreducible] prepared

private def setup : (isa : Bool) → Setup (target isa)
  | false => .overOrdered (prepared false) (fun _ _ _ => [])
      (Lists.Unfoldr.adapter .hol (prepared false).groups (fun _ _ _ _ => [])) rfl
  | true => .combined (prepared true)
      (Lists.Unfoldr.adapter .isabelle (prepared true).groups (fun _ _ _ _ => [])) rfl

private def linked (isa : Bool) :=
  raw.link (setup isa).rules (setup isa).prepared.types (setup isa).hooks (by cases isa <;> lem_rfl)

private theorem allocations (isa : Bool) :
    PreservesAllocations (setup isa).prepared.rules (setup isa).rules := by
  cases isa
  · exact (ordered _ _).trans (unfoldr _)
  · exact unfoldr _

private theorem specs (isa : Bool) : SpecPolicy (setup isa).prepared (setup isa).rules := by
  cases isa
  · exact SpecPolicy.unfoldr (SpecPolicy.ordered _ _) rfl
  · exact SpecPolicy.unfoldr (SpecPolicy.standard _) rfl

private def read (isa : Bool) :=
  reader (setup isa) (allocations isa) (preservesDescription (specs isa))

private def rows (isa : Bool) :=
  (read isa).report (linked isa).development rfl rfl

private theorem covered (isa : Bool) : (rows isa).all (·.accepted) := by cases isa <;> lem_rfl

private def checked (isa : Bool) :=
  (read isa).certificate (linked isa).development rfl rfl
    (((read isa).report_all _ rfl rfl).symm.trans (covered isa))

-- The same history contains twelve installations, an ordinary
-- definition and a false claim. The report justifies an entire tree.
example (isa : Bool) : (rows isa).length = 14 ∧ (linked isa).development.claims.map (·.run) = [false] := by
  cases isa <;> constructor <;> lem_rfl

example (isa : Bool) : (checked isa).tree.Matches
    (Reconstruction.Expression.Read.Combined.Guarded.alignment (setup isa).prepared
      (bundle (setup isa) (allocations isa) (preservesDescription (specs isa))).law) :=
  (checked isa).matches

open Core CrossTarget.Scheduled

private def structural (isa : Bool) :=
  ((sites (linked isa).development.files).attach.find? (fun z => z.val.pub == Basic.structuralSite)).get
    (by cases isa <;> lem_rfl)

private def evidence (isa : Bool) :=
  let z := (structural isa).val
  let pre := (linked isa).development.files.extension
  (Basic.Installation.atInstallation? (setup isa).prepared (setup isa).incl
    (z.through.rules_eq.symm.trans pre.rules_eq) (z.through.types_eq.symm.trans pre.types_eq) z.install).get
    (by cases isa <;> lem_rfl)

private def ref (isa : Bool) :=
  (Shallow.value? (linked isa).development Basic.Op.structural.key Basic.Op.structural.scheme).get
    (by cases isa <;> lem_rfl)

-- Equality on an infinite function space needs no executable comparison.
example (isa : Bool) (f g : Nat → Bool) :
    (ref isa).apply (fun _ => ⟨Nat → Bool, fun _ => false⟩) f g = true ↔ f = g :=
  (Basic.Installation.designated _ (structural isa).property (evidence isa)).shallow
    (ref isa) (by cases isa <;> lem_rfl) (fun _ => ⟨Nat → Bool, fun _ => false⟩) f g

-- Keep the original specification, publication and scheme but install a wrong body.
private def wrong (isa : Bool) : Bool :=
  let z := (structural isa).val
  let hr := z.through.rules_eq.symm.trans (linked isa).development.files.extension.rules_eq
  let f := Extension.add z.before Basic.Op.structural.key Basic.Op.structural.scheme
    (.lam (.lam (.bool true))) (by cases isa <;> lem_rfl)
  (Basic.Installation.check? hr (evidence isa).full f z.scope z.pub z.decl).isSome

example (isa : Bool) : wrong isa = false := by cases isa <;> lem_rfl

private def pair (isa : Bool) :=
  ((sites (linked isa).development.files).attach.find? (fun z => z.val.pub.unavailable.isSome)).get
    (by cases isa <;> lem_rfl)

private def pairEvidence (isa : Bool) :=
  let z := (pair isa).val
  (Basic.Installation.Pair.check? (setup isa).rules.target z.install.extension z.scope z.decl z.pub).get
    (by cases isa <;> lem_rfl)

example (isa : Bool) {v} (prior : Extension v (linked isa).development.world) :
    v.lookup Basic.Op.pairBy.key = none ∧ v.familyAt Basic.Op.pairBy.key = none := by
  obtain ⟨x, _⟩ := (pairEvidence isa).down
  exact Basic.Installation.Pair.absent _ (pair isa).property x (by cases isa <;> lem_rfl) prior

-- Even the correct componentwise algorithm is not installed by this val.
private def invented (isa : Bool) : Bool :=
  let z := (pair isa).val
  let f := Extension.add z.before Basic.Op.pairBy.key Basic.Op.pairBy.scheme
    (Basic.pairBy.map z.before.data) (by cases isa <;> lem_rfl)
  (Basic.Installation.Pair.check? (target isa) f z.scope z.decl z.pub).isSome

example (isa : Bool) : invented isa = false := by cases isa <;> lem_rfl

run_elab do
  for n in [``checked, ``evidence, ``Basic.Installation.designated, ``Basic.Installation.target_iff,
      ``Basic.Installation.Binding.agrees_of_full, ``pairEvidence, ``Basic.Installation.Pair.declaration,
      ``Basic.Installation.Pair.absent] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end
end Silmaril.Logic.Lem.Library.Whole.Tests
