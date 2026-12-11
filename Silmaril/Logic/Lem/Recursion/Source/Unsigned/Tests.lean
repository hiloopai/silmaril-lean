module

import all Silmaril.Logic.Lem.Shallow.Whole
import Silmaril.Logic.Lem.Recursion.Source.Unsigned.Standard
meta import Silmaril.Logic.Lem.Recursion.Source.Unsigned.Standard
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Lean.Util.CollectAxioms

/-! # Check fresh mutual names at their original source jobs -/

namespace Silmaril.Logic.Lem.Recursion.Source.Unsigned.Tests
open Core Reconstruction
open scoped Shallow

set_option maxRecDepth 11000

private def parity := lem_files% [
  "client.lem" => "import Parity
lemma two : forall x y. Parity.f [x; y]
assert odd : Parity.g [[true]]",
  "parity.lem" => "let keep x = x
let rec f [] = true
and g (x :: xs) = keep (f xs)
and f (x :: xs) = g xs
and g [] = false"]

private def texts {ss} (_ : Shallow.Parsed ss) := ss
private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def linked (isa : Bool) : Lem.Standard.Linked (target isa) (texts parity) :=
  parity.standard (target isa) (by cases isa <;> decide +kernel)

example (isa : Bool) : Lem.Standard.linkSources (target isa) (texts parity) = .ok (linked isa) :=
  parity.standard_ok _

attribute [local irreducible] linked

-- Select the simultaneous contract explicitly. Its law includes the
-- original indexed bodies, their source equations and GroupTargets.
private def reader {t} (p : Lem.Standard.Prepared t) :=
  Expression.Read.Combined.Guarded.reader p ((Written.standardReader p).atTypes p.types).install 64

private noncomputable def checked (isa : Bool) :=
  Shallow.readWhole (linked isa) (reader (linked isa).prepared) (by cases isa <;> lem_rfl)

private def two (isa : Bool) := Shallow.namedObligation (linked isa).development ["Client", "two"]
  (by cases isa <;> lem_rfl)
private def odd (isa : Bool) := Shallow.namedObligation (linked isa).development ["Client", "odd"]
  (by cases isa <;> lem_rfl)

-- The lexical job had no pending signatures. Both exports and all
-- four operands belong to the same installation in the final history.
private def jobs {t ss} (d : Lem.Standard.Linked t ss) :=
  (CrossTarget.Scheduled.sites d.development.files).map fun a =>
    (a.scope.path, a.scope.pending.length, a.pub.values, (Whole.operands a.decl.val).length)

example (isa : Bool) : jobs (linked isa) = [(["Parity"], 0, ["f", "g"], 4)] := by cases isa <;> lem_rfl

example (isa : Bool) : Whole.ChainTree.erase _ (checked isa).tree.files = parity.val.reverse :=
  (Whole.ChainTree.erase_eq _ (checked isa).tree.files).trans (by cases isa <;> lem_rfl)
example (isa : Bool) : (two isa).claim.body.params.length = 1 := by cases isa <;> lem_rfl

private theorem even_two (isa : Bool) : (two isa).Holds := by cases isa <;> intro δ ρ <;> lem_rfl
private theorem odd_one (isa : Bool) : (odd isa).Holds := by cases isa <;> intro δ ρ <;> lem_rfl

example (isa : Bool) : (checked isa).SourceHolds (two isa) :=
  ((checked isa).source_iff _).mpr (even_two isa)
private theorem client (isa : Bool) : Shallow.TargetsHold (linked isa).development := by
  cases isa <;> lem_targets [even_two _, odd_one _]

-- A match and a signed second member anchor a ground scheme for the
-- absent first name. A conflicting promise cannot be overwritten.
private def mixed := "val g : list bool -> bool
let rec f l = match l with [] -> true | x :: xs -> if x then g xs else false end
and g l = match l with [] -> false | x :: xs -> f xs end
assert ok : f [true; false]"

private def links (t : Surface.Target) (src : String) := Lem.Standard.linkSources t [("mixed.lem", src)]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let matchesOnly := (mixed.replace "val g : list bool -> bool" "").replace "if x then g xs else false" "g xs"
  [mixed, matchesOnly, "val g : forall 'a. list 'a -> bool\n" ++ matchesOnly].all fun src =>
    match links t src with
    | .error _ => false
    | .ok d => (Whole.reportLinked d).all (·.accepted) && d.development.claims.map (·.run) == [true]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  !(links t (mixed.replace "list bool -> bool" "list bool -> list bool")).isOk &&
  !(links t (mixed.replace "f xs end" "f l end")).isOk &&
  !(links t ("let f x = x\n" ++ mixed)).isOk &&
  !(links t "let rec f x = true and g y = false").isOk

-- An annotated nil pattern lies outside the automatic proposal.
-- Supply only type schemes. The original result annotation, helper,
-- recursive arguments and every member's rank are still checked.
private def steps := lem_files% ["steps.lem" => "let then_do p q x = q (p x)
let rec f ([] : list ('a -> 'a)) = fun x -> x
and f (x :: xs) = g xs
and g [] = fun x -> x
and g (x :: xs) : 'a -> 'a = then_do x (f xs)"]

private def sig : Elaboration.Signature :=
  ⟨["a"], .arr (.list (.arr (.param 0) (.param 0))) (.arr (.param 0) (.param 0))⟩
private def adds : Schemes := [("f", sig), ("g", sig)]

private def plan (isa : Bool) :=
  (Shallow.success (Lem.Standard.prepare (target isa) steps.val) (by cases isa <;> decide +kernel)).val

private def withSchemes (isa : Bool) (xs : Schemes) :=
  hooks (plan isa) fun s _ => if s.path == ["Steps"] then some xs else none

example (isa : Bool) : (Lem.Standard.linkFiles (target isa) steps.val).isOk = false := by
  cases isa <;> lem_rfl

private def supplied (isa : Bool) : Lem.Standard.Linked (target isa) (texts steps) :=
  ⟨plan isa, steps.link _ _ (withSchemes isa adds) (by cases isa <;> decide +kernel)⟩

attribute [local irreducible] supplied

private noncomputable def suppliedMatch (isa : Bool) :=
  Shallow.readWhole (supplied isa) (reader (supplied isa).prepared) (by cases isa <;> lem_rfl)

example (isa : Bool) : jobs (supplied isa) = [(["Steps"], 0, ["f", "g"], 4)] := by cases isa <;> lem_rfl

private def compose (isa : Bool) :=
  (Shallow.value? (supplied isa).development ["Steps", "g"] sig.scheme).get (by cases isa <;> lem_rfl)

private theorem alternate (isa : Bool) (A : Type) (x : A) (p q r : A → A) :
    (lem_at% (compose isa) [⟨A, x⟩]) [p, q, r] x = r (p x) := by cases isa <;> lem_rfl

private def accepts (isa : Bool) (xs : Schemes) : Bool :=
  (Elaboration.linkFilesWith (plan isa).rules (plan isa).types (withSchemes isa xs) steps.val).isOk

#guard [false, true].all fun isa =>
  accepts isa adds && !(accepts isa adds.reverse) && !(accepts isa adds.tail) &&
    !(accepts isa (adds ++ [("other", sig)])) &&
    !(accepts isa [("f", sig), ("g", ⟨["a"], .arr (.list (.param 0)) .bool⟩)])

-- Do not fall back to the working inference route on a bad supply.
#guard [false, true].all fun isa =>
  let p := (linked isa).prepared
  !(Elaboration.linkFilesWith p.rules p.types (hooks p fun _ _ => some adds) parity.val).isOk

/-- Exact source strings in import order for the pinned compiler test. -/
public def fixtures : List (List (String × String)) :=
  [(texts parity).reverse, [("mixed.lem", mixed)], texts steps]

run_cmd do
  for n in [``checked, ``client, ``suppliedMatch, ``alternate, ``Written.named_targets_iff,
      ``Inputs.pending, ``Accepted.declares, ``Written.mutual_job, ``Accepted.portable] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Recursion.Source.Unsigned.Tests
