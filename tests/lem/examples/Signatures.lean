module

import Lean.Data.Json
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex
import all Init.Data.Order.Factories
import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Replay
meta import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Signature blocks, re-exports and attempted uses -/

namespace Silmaril.Logic.Lem.Tests.Signatures
open Elaboration Shallow Unavailable.Signatures
open scoped Shallow
set_option maxRecDepth 6000
set_option Elab.async false

lem_file owner "a.lem" => "module M = struct val f : bool -> bool end"
lem_file facade "b.lem" => "include import A module N = A.M"
def files := facade.append owner

private def path : Key := ["A", "M"]
private def key := path ++ ["f"]
private def sig : Signature := ⟨[], .arr .bool .bool⟩
private def inspect {t reg w fs} (b : Build t reg w fs) :=
  let ns := publicNames b.exports
  b.files.jobs.any (issued path "f" sig) && b.separated &&
    ((ns.resolve default ["B", "M", "f"]).toOption.map Subtype.val) == some key &&
    ((ns.resolve default ["B", "N", "f"]).toOption.map Subtype.val) == some key

theorem checked (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) :
    (linkFilesWith (rules t path) .unit (adapter t path .unit).hooks files.val).map inspect =
      .ok true := by
  rcases on with rfl | rfl <;> lem_rfl

/-- No link-success or unavailability premise for the two original test strings. -/
theorem reexport (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) :
    ∃ b, linkFilesWith (rules t path) .unit (adapter t path .unit).hooks files.val = .ok b ∧
      Absent b path "f" sig ∧
      ((publicNames b.exports).resolve default ["B", "M", "f"]).toOption.map Subtype.val = some key ∧
      ((publicNames b.exports).resolve default ["B", "N", "f"]).toOption.map Subtype.val = some key := by
  have h := checked t on
  cases eq : linkFilesWith (rules t path) .unit (adapter t path .unit).hooks files.val with
  | error e => rw [eq] at h; cases h
  | ok b =>
    rw [eq] at h
    have ok : inspect b = true := Except.ok.inj h
    simp only [inspect, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨b, rfl, absent b ok.1.1.1 ok.1.1.2, ok.1.2, ok.2⟩

private def sources {ss} (_ : Parsed ss) := ss

private def after (t : Surface.Target) : Bool := Id.run do
  let hooks := (adapter t path .unit).hooks
  let .ok a := linkSourcesWith (rules t path) .unit hooks (sources owner) | return false
  let .ok b := linkAfter hooks a.development facade.val | return false
  for path in ["B.M.f", "B.N.f"] do
    let .ok client := parseSources [("c.lem", "import B let use_f = " ++ path)] | return false
    let .error e := linkAfter hooks b client | return false
    unless e.span.start.file == "c.lem" && e.message.contains "unavailable" do return false
  return inspect b && b.world.vacant key

private def run (t : Surface.Target) (ss : Sources) (opt := ["A"]) : Check Bool :=
  match parseSources ss with
  | .error e => .error e
  | .ok fs =>
    match Standard.prepare t fs with
    | .error e => .error e
    | .ok p =>
      let hooks := (p.adapter.combine (adapter t opt p.types) rfl).hooks
      (linkSourcesWith _ p.types hooks ss).map fun b =>
        (publicNames b.development.exports).unavailableAt ["A", "f"] |>.isSome

private def probes : List (String × Option Bool × Bool) := [
  ("val f : bool", some true, true),
  ("val f : bool val g : bool", some true, true),
  ("val f : bool let f = true", some false, true),
  ("val f : forall 'a. 'a -> 'a", some true, true),
  ("type b = | F | G val f : b", some true, true),
  ("type b = | f | G val f : b", none, false),
  ("val f : bool type b = | f | G", none, false),
  ("type b = <| f : bool |> val f : b", none, true),
  ("include import Prior val f : bool", none, true),
  ("val f : bool open import Prior", none, true),
  ("val f : bool val f : bool", none, false),
  ("val f : bool let g = f", none, false),
  ("val f : missing", none, false),
  ("val f : bool let g = false", none, true),
  ("val f [`alt`] : bool", none, true),
  ("open import Prior val f : bool", none, true)]

private def prior := ("prior.lem", "let f = true")
private def test (t : Surface.Target) : Bool :=
  after t && probes.all (fun (src, expected, _) => (run t [("a.lem", src), prior]).toOption == expected) &&
    !(run t [("a.lem", "val f : bool")] ["Other"]).isOk &&
    !(Standard.linkSources t [("a.lem", "val f : bool")]).isOk

#guard test .hol && test .isabelle

run_elab do
  for n in [``reexport, ``eligible_iff, ``Origin.noProducer, ``absent] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} uses unexpected axiom {a}"

end Silmaril.Logic.Lem.Tests.Signatures

open Silmaril.Logic.Lem.Tests.Signatures in
public def main : IO Unit :=
  IO.println (Lean.toJson (sources files ++ [prior], probes)).compress
