module

import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Replay
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # The Coq-only measure in Cmm

This fixture takes [lines 282–292](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L282-L292)
verbatim, with a Boolean execution type in place of the Cmm records.
See NOTICES/Lem/LICENSE. The client is new.
-/

namespace Silmaril.Logic.Lem.Tests.Inactive
open Elaboration Shallow
open scoped Shallow

lem_file owner "cmm.lem" => "type complete_execution = bool
type named_predicate_tree =
    Leaf of (complete_execution -> bool)
  | Node of list (string * named_predicate_tree)


val named_predicate_tree_measure : forall. named_predicate_tree -> nat
let {coq} named_predicate_tree_measure t =
  match t with
    | Leaf _ -> 0
    | Node l -> 1 + length l
  end
"

lem_file client "client.lem" => "import Cmm
declare ascii_rep function Cmm.named_predicate_tree_measure = `measure`"

def inputs := client.append owner

def inspect {t fs} (a : Σ p : Standard.Prepared t, DevelopmentWith p.rules p.types fs) : Bool :=
  let b := a.2
  let k := ["Cmm", "named_predicate_tree_measure"]
  let ns := publicNames b.exports
  let sig : Signature := ⟨[], .arr (Library.Scalar.atom ["Cmm"] "named_predicate_tree") .nat⟩
  b.order.map (·.filename) == ["cmm.lem", "client.lem"] &&
    ((ns.resolve default ["Client", "measure"]).toOption.map Subtype.val) == some k &&
    decide (ns.unavailableAt k = some sig) && b.world.vacant k

set_option maxRecDepth 8000 in
theorem checked (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t inputs.val).map inspect = .ok true := by
  rcases on with rfl | rfl <;> lem_rfl

def sourcesOf {ss} (_ : Parsed ss) := ss

def use (name : String) := "\nlet g = " ++ name

private def rejects (t : Surface.Target) (name : String) : Bool :=
  match Standard.linkSources t ((sourcesOf inputs).map fun (file, text) =>
    (file, if file == "client.lem" then text ++ use name else text)) with
  | .error e => e.span.start.file == "client.lem" && e.span.start.line == 3 &&
      e.message.contains "unavailable on the selected target"
  | .ok _ => false

def spellings := ["Cmm.named_predicate_tree_measure", "measure"]

#guard [Surface.Target.hol, .isabelle].all fun t => spellings.all (rejects t)

run_elab do
  for name in [``Standard.Linked.inactiveSpec, ``Unavailable.Inactive.Body.plain_inactive, ``checked] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Tests.Inactive

open Silmaril.Logic.Lem.Tests.Inactive in
/-- Compare the exact declaration slice and the two importing clients
with a built checkout of the pin. Lem also checks the inactive RHS,
so it needs the original Pervasives imports for the list operations. -/
public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the built Lem checkout")
  let src ← IO.FS.realPath path
  let [(c, imports), (f, text)] := sourcesOf inputs | throw (IO.userError "expected two files")
  let original ← IO.FS.readFile (src / "examples/cpp/cmm.lem")
  let decls := ((original.splitOn "\n").drop 281).take 11
  unless text == "type complete_execution = bool\n" ++ String.intercalate "\n" decls ++ "\n" do
    throw (IO.userError "Cmm declaration slice differs")
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / f) ("open import Pervasives\n" ++ text)
    for (flag, target) in [("-hol", "hol"), ("-isa", "isabelle")] do
      for name in "" :: spellings do
        IO.FS.writeFile (dir / c) (if name.isEmpty then imports else imports ++ use name)
        let r ← IO.Process.output {
          cmd := (src / "lem").toString, args := #[flag, "-wl", "ign", f, c],
          cwd := some dir, env := #[("LEMLIB", some (src / "library").toString)] }
        let expected := "unbound variable for targets {" ++ target ++ "}: " ++
          (name.splitOn ".").getLastD ""
        let ok := if name.isEmpty then r.exitCode == 0
          else r.exitCode == 1 && r.stderr.contains expected && r.stderr.contains "line 3"
        unless ok do throw (IO.userError s!"unexpected {target} result for {name}: {r.stderr}")
      IO.println s!"{target} checked the unused signature and rejected both selected spellings"
