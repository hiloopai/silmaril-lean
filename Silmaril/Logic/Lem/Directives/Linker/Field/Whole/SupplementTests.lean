module

import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Supplement
import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Adapter
meta import Lean.Util.CollectAxioms

/-! # A field template depending on an earlier nominal recursion -/

namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.SupplementTests
open Core Elaboration
open Reconstruction.Whole (Bundle BatchTree)
open Reconstruction.Expression.Read.Combined
open scoped Shallow
set_option maxRecDepth 65536

private def parsed := lem_files% [
  "forest.lem" => "type tree = Tip of bool | Fork of tree
let rec walk (t:tree) : bool = match t with Tip b -> b | Fork x -> walk x end
type row = <| root : bool; flag : bool; spare : bool |>
let no = false
let descend b = walk (Fork (Tip b))
declare ascii_rep field flag = `alias`
declare hol target_rep field alias r = descend r.root
declare hol target_rep field spare r = `F`
declare isabelle target_rep field alias r = descend r.root
declare isabelle target_rep field spare r = `False`",
  "client.lem" => "open import Forest
let v = <| root = false; alias = true; spare = true |>
assert slot : v.alias
assert candidate : descend v.root"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def prep (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) parsed.val) (by cases isa <;> lem_rfl)).val
private def want (k : Key) := k == ["Forest", "walk"]
private def hooks (isa : Bool) := (Recursion.Nominal.Mutual.Written.adapterFor (prep isa) want).hooks
private def linked (isa : Bool) := parsed.link _ _ (hooks isa) (by cases isa <;> lem_rfl)

private def assign (name : String) : Assignment := fun w t text _ => do
  guard ((t == .hol && text == "F") || (t == .isabelle && text == "False"))
  let ⟨sig, c⟩ ← w.lookup ["Forest", name]
  return ⟨sig, c, fun _ => .bool⟩

private def bundle {t} (p : Standard.Prepared t) (A : Assignment) :
    Bundle (some (Bundle.nominalRules p want)) p.types :=
  let own := (Owns.written want).union (.standard p) rfl
  (Bundle.nominal p want).union (Bundle.ofReader (readerWith own A) p.types)

private def full (isa : Bool) (A : Assignment) :=
  let p := prep isa
  Guarded.readerWith p (Bundle.nominalComponent p want) (bundle p A).install 32 (hooks isa)

private theorem matched (isa : Bool) :
    let d := linked isa
    ∃ x : BatchTree _ (target isa) d.inputs (Reconstruction.eraseBuild d.development),
      x.Matches (Guarded.alignment (prep isa) (bundle (prep isa) (assign "no")).law) :=
  (full isa (assign "no")).covers _ rfl rfl (by cases isa <;> lem_rfl)

-- Check the original recursive and field jobs in the same history.
private def selected : Job → Option Nat
  | .install _ ⟨l, .value (.recursive ..)⟩ _
  | .install _ ⟨l, .directive (.asciiRep _ .field ..)⟩ _
  | .install _ ⟨l, .directive (.termRep _ .field ..)⟩ _ => some l.start.line
  | _ => none

private theorem scheduled (isa : Bool) :
    (Reconstruction.eraseBuild (linked isa).development).chain.jobs.filterMap selected =
      if isa then [2, 6, 9, 10] else [2, 6, 7, 8] := by cases isa <;> lem_rfl

private def declined (isa : Bool) (A : Assignment) : List Nat :=
  ((full isa A).report (linked isa).development rfl rfl).filterMap fun result =>
    if result.accepted then none else some result.span.start.line

-- Both missing and incorrectly typed assignments lose exactly the quotation.
private theorem rejected (isa : Bool) :
    declined isa unassigned = [if isa then 10 else 8] ∧
    declined isa (assign "walk") = [if isa then 10 else 8] := by
  cases isa <;> constructor <;> lem_rfl

#guard [false, true].all fun isa => (linked isa).development.claims.map Claim.run == [true, false]

private theorem outer {t} (p : Standard.Prepared t) (level : String → Nat) :
    Owns p.groups (Bundle.mappedRules (Bundle.nominalRules p want) level) :=
  (Owns.mapped level).union ((Owns.written want).union (.standard p) rfl) rfl

-- Even an alternative that preserves the frame cannot omit a Lem RHS.
private theorem omitted {t} (p : Standard.Prepared t) (r : Rules) (eq : r.target = t)
    {w s l path xs rhs pub} (body : tokenOnly (.replacement rhs) = false)
    (bad : r.declarationStep w s ⟨l, .directive (.termRep t .field path xs (.replacement rhs))⟩ pub w []) :
    ¬ Owns p.groups (r.union p.rules eq) := by
  intro own
  have rule := (own w s _ pub w .term).2 [] (.inl bad)
  cases rule with | external _ _ h => simp [body] at h

public def oracleInputs : List (String × String) := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed

run_elab do
  for name in [``OwnsAt.union_iff, ``Owns.union, ``Owns.standard, ``Owns.written, ``Owns.mapped,
      ``matches_step, ``readyAt, ``covered_iff_suppliedAt, ``readerWith, ``matched, ``scheduled,
      ``rejected, ``outer, ``omitted] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.SupplementTests
