module

import all Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Library.Structural.Combinators
meta import Lean.Util.CollectAxioms

/-! # Reading whole Standard histories at both target selections -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.StandardTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 65536

def files := lem_files% [
  "client.lem" => "import Lib
    indreln [P : bool -> bool -> bool -> bool witness type W; check chk;
      outputs : input -> output -> output -> list]
      seed : forall (x : bool). x ==> P x true false
    assert seen : P (Lib.ok Lib.Tag) true false
    assert swapped : P (Lib.ok Lib.Tag) false true",
  "lib.lem" => "type t = | Tag
    val ok : t -> bool
    let ok x = true
    let (left,right) : bool * bool = (true,false)
    let {ocaml} inactive = true
    val first : forall 'a ''n. ''n >= 1 => vector 'a ''n -> 'a
    let first xs = xs.[0]
    val relay : list bool -> bool
    val scan : list bool -> bool
    let rec relay xs = scan xs
    and scan xs = match xs with
      | [] -> true
      | x :: ys -> if x then relay ys else false
    end"]

abbrev texts {ss} (_ : Shallow.Parsed ss) := ss

def project (isa : Bool) : Standard.Linked (if isa then .isabelle else .hol) (texts files) :=
  match isa with
  | false => lem_standard% files .hol
  | true => lem_standard% files .isabelle

theorem linked (isa) : Standard.linkSources _ _ = .ok (project isa) := by
  cases isa <;> exact files.standard_ok (by decide +kernel)

theorem covered (isa : Bool) : (readLinked? (project isa)).isSome := by
  cases isa <;> decide +kernel

def checked (isa : Bool) := (readLinked? (project isa)).get (covered isa)

theorem matched (isa : Bool) :
    (checked isa).tree.Matches (Expression.Read.Combined.Guarded.alignment (project isa).prepared
      (Bundle.standard (project isa).prepared).law) :=
  (checked isa).matches

/-- The reader covers even the false claim. -/
theorem observed (isa : Bool) : (project isa).development.claims.map Claim.run = [true, false] := by
  cases isa <;> lem_rfl

theorem projected (isa : Bool) :
    (goals (project isa).development (checked isa).tree (matched isa)).map GoalTree.claim =
      (project isa).development.obligations :=
  goals_eq _ _ _

/-- Fuel exhaustion drops the entire certificate. -/
theorem tooShallow (isa : Bool) : (readLinked? (project isa) 0).isNone := by
  cases isa <;> decide +kernel

def methods := lem_files% ["calls.lem" => "
  class (C 'a) val tag : 'a -> bool end
  instance (C bool) let tag b = b end
  val keep : forall 'a. C 'a => 'a -> bool
  let keep x = tag x
  assert use : keep true"]

def calls (isa : Bool) := methods.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

theorem dictionaries (isa : Bool) : (readLinked? (calls isa)).isSome := by
  cases isa <;> lem_rfl

def quoted := lem_files% ["flags.lem" => "
  type row = <| flag : bool |>
  let no = false
  declare hol target_rep field flag r = `F`
  declare isabelle target_rep field flag r = `False`
  assert seen : true"]

def flags (isa : Bool) := quoted.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

theorem declines (isa : Bool) :
    (reportLinked (flags isa)).map (fun x => (x.fileIndex, x.jobIndex, x.accepted)) =
      [(0,0,true), (0,1,true), (0,2,false), (0,3,true)] := by
  cases isa <;> lem_rfl

def assignment : Directives.Linker.Field.Whole.Assignment := fun w t text _ => do
  guard ((t == .hol && text == "F") || (t == .isabelle && text == "False"))
  let ⟨sig, c⟩ ← w.lookup ["Flags", "no"]
  return ⟨sig, c, fun _ => .bool⟩

theorem supplied (isa : Bool) :
    let d := flags isa
    let B := (Bundle.standard d.prepared).union (Bundle.fields d.prepared assignment)
    (B.readDevelopment? d.prepared d.development).isSome := by
  cases isa <;> lem_rfl

def templates := lem_files% ["template.lem" => "
  val first : forall 'a 'b. 'a -> 'b -> 'a
  let inline first x y = x
  declare hol target_rep function first = `K`
  assert seen : first true false"]

def inlineLink (isa : Bool) := templates.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

theorem quotations (isa : Bool) : (readLinked? (inlineLink isa)).isSome := by
  cases isa <;> lem_rfl

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

/-- The alias specification and plain binding in Lem's `library/function.lem:50–51`. -/
private def aliasLink (isa : Bool) :=
  Library.Structural.Combinators.applyFiles.standard (target isa) (by cases isa <;> lem_rfl)

theorem aliased (isa : Bool) :
    (reportLinked (aliasLink isa)).map JobResult.accepted = [true, true] := by
  cases isa <;> lem_rfl

-- The two signatures are from Lem 3802cb04, library/set.lem:66,113 (NOTICES/Lem/LICENSE).
private def sets := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
    class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering end",
  "set.lem" => "open import Basic_classes
    val emptyBy : forall 'a. ('a -> 'a -> ordering) -> set 'a
    val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool"]

private def collection (isa : Bool) := sets.standard (target isa) (by cases isa <;> lem_rfl)

theorem suppliedAndAbsent (isa : Bool) :
    let d := collection isa
    (readLinked? d).isSome ∧ (d.development.world.lookup ["Set", "IN"]).isSome ∧
      (d.development.world.lookup ["Set", "emptyBy"]).isNone := by
  cases isa <;> exact ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private def bools := lem_files% ["bool.lem" => "
  val not : bool -> bool
  let not x = match x with true -> false | false -> true end
  assert negated : not false"]

private def negation (isa : Bool) := bools.standard (target isa) (by cases isa <;> lem_rfl)

theorem boolean (isa : Bool) : (readLinked? (negation isa)).isSome := by cases isa <;> lem_rfl

open Library.Boolean.Installation in
/-- For this link the Boolean policy suffices at every installation.
The meaning conditions on the data basis and lexical inputs. -/
theorem booleanInputs (isa : Bool) (I : Development.InstallPolicy) :
    let d := negation isa
    Standard.Denotation.Whole.Justified
      (Expression.Read.Combined.Guarded.alignment d.prepared (law (target isa)))
      (meaning (target isa)) d.development I :=
  let d := negation isa
  let cert := Bundle.booleans.readDevelopment? d.prepared d.development
  (cert.get (by cases isa <;> lem_rfl)).justified (fun _ h => inputLaw I h)

private def descFiles := lem_files% [
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "function_extra.lem" => "open import Maybe
    val THE : forall 'a. ('a -> bool) -> maybe 'a"]

noncomputable section
private def prepared (isa : Bool) := Shallow.success
  (Standard.linkFiles (target isa) descFiles.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)

private def description (isa : Bool) :=
  Standard.Linked.mk (prepared isa).val.1 ⟨descFiles.val, descFiles.property, (prepared isa).val.2⟩

private theorem originalDescription (isa : Bool) :
    Standard.linkSources (target isa) _ (profile := Standard.mathematical (target isa)) = .ok (description isa) :=
  Standard.linkSources_of_files descFiles.property (prepared isa).property

theorem described (isa : Bool) : (readLinked? (description isa)).isSome := by cases isa <;> lem_rfl

private def part (isa : Bool) :=
  Bundle.mappedComponent (description isa).prepared.rules (fun _ => 0) (description isa).prepared.types

private def extended (isa : Bool) :=
  descFiles.link _ _ ((description isa).prepared.adapter _ (part isa)) (by cases isa <;> lem_rfl)

/-- Compare the same two installations. Allocation inversion alone leaves THE open. -/
private def report (isa addDescription : Bool) :=
  let p := (description isa).prepared
  let back := Supplement.mapped (r := p.rules) (fun _ => 0)
  let B := (Bundle.component p (part isa)).withAllocations p back.allocations
  let B := if addDescription then B.withDescription p back.description else B
  ((B.readerWith p (part isa)).report (extended isa).development rfl rfl).map JobResult.accepted

theorem descriptionCheck (isa : Bool) : report isa false = [true, false] ∧ report isa true = [true, true] := by
  cases isa <;> constructor <;> lem_rfl

end

run_elab do
  for name in [``matched, ``observed, ``projected, ``tooShallow, ``quotations, ``dictionaries, ``declines, ``supplied,
      ``suppliedAndAbsent, ``aliased, ``originalDescription, ``described, ``descriptionCheck, ``boolean, ``booleanInputs, ``Certificate.justified,
      ``Saved.Reading.unique, ``reportLinked_all, ``ReaderAt.report_nodup, ``ReaderAt.certificate] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Reconstruction.Whole.StandardTests
