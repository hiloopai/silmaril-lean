module

import all Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Whole
meta import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Whole
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
meta import Lean.Util.CollectAxioms

/-! # A commented comparison stays unavailable through a record import -/

namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Tests
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def path : Key := ["MachineDefTypes"]
private def name := "compare_instruction_instance"
private def sig : Signature :=
  let a := Library.Scalar.atom path "instruction_instance"
  ⟨[], a.arr (a.arr (Library.Scalar.atom ["Basic_classes"] "ordering"))⟩

private def files := lem_files% [
  "basic_classes.lem" => "type ordering = | LT | EQ | GT",
  "machineDefTypes.lem" => "open import Basic_classes
type instruction_instance = <| seen : bool |>
val compare_instruction_instance : instruction_instance -> instruction_instance -> ordering
(* let inline {ocaml} compare_instruction_instance x y = EQ *)
type saved = <| arg : instruction_instance |>",
  "facade.lem" => "include import MachineDefTypes"]

private def rivals := lem_files% ["machineDefTypes.lem" => "
let {ocaml} compare_instruction_instance x y = EQ
open import Basic_classes
type rival = <| compare_instruction_instance : bool |>"]

private def use := lem_files% ["client.lem" => "import Facade
let attempt = Facade.compare_instruction_instance"]

private def probe (t : Surface.Target) : Bool := Id.run do
  let .ok p := Standard.prepare t files.val | return false
  let mix := p.adapter.combine (adapter t path p.types) rfl
  let .ok b := linkFilesWith _ _ mix.hooks files.val | return false
  let .error e := linkAfter mix.hooks b use.val | return false
  unless e.span.start.file == "client.lem" && e.span.start.line == 2 do return false
  let [rs] := rivals.val | return false
  let key := path ++ [name]
  let hits := (CrossTarget.Scheduled.sites b.files).filterMap fun z => do
    let hr := z.through.rules_eq.symm.trans b.files.extension.rules_eq
    let hd := z.through.types_eq.symm.trans b.files.extension.types_eq
    guard (Whole.install path hr hd z.install).isSome
    let s := z.scope
    let check := Whole.check? t path z.install.extension
    let i := p.classes.trans (Component.left (a := p.rules) (b := rules t path) rfl)
    let hidden := i.note hr (.replacement key)
    return issued path name sig z.job &&
      (Whole.install ["Other"] hr hd z.install).isNone &&
      (check s z.decl (specPub name none ⟨[], .bool⟩)).isNone &&
      (check s z.decl {z.pub with awaitUndefined := true}).isNone &&
      (check s z.decl {values := [name]}).isNone &&
      (Whole.check? t path (.note z.before hidden) s z.decl z.pub).isNone &&
      (z.decl :: rs.decls).all fun d =>
        (check {s with block := s.block ++ [d], remaining := s.remaining ++ [d]} z.decl z.pub).isNone
  return hits == [true] && b.separated && b.world.vacant key &&
    (publicNames b.exports).unavailableAt key == some sig

private theorem tested : probe .hol && probe .isabelle := by lem_rfl

run_elab do
  for n in [``Whole.install, ``Whole.preserves, ``Whole.Header.absent, ``tested] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} uses unexpected axiom {a}"

end Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Tests
