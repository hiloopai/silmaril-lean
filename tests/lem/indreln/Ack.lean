module
import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms
meta import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms
import tests.lem.indreln.Acknowledge
meta import tests.lem.indreln.Acknowledge
import tests.lem.indreln.Transitions
meta import tests.lem.indreln.Transitions
import tests.lem.examples.PPC
meta import tests.lem.examples.PPC

/-! # Rule operands and the acknowledgement in the original Isabelle System imports -/

namespace Silmaril.Logic.Lem.Tests
open Elaboration

/-- Check the issued job without changing the hooks' selection, terms or model. -/
private def covered {r D} (own : Indreln.Source.Adapter.OwnsRelations r) (h : Hooks (some r) D) :
    Hooks (some r) D :=
  {h with installKeys := fun w hr hd s d pub go =>
    if d.val matches .relations .. then
      (h.runInstallKeys w hr hd s d pub go).map fun x => x.bind fun i =>
        if ((Indreln.Source.Coverage.Inputs.reader own).install hr i).isSome then .ok i
        else reject d.span "unaligned relation installation"
    else h.installKeys w hr hd s d pub go}

private def counts (jobs : List Job) (name : String) : List (List String × Nat × Nat) :=
  jobs.filterMap fun
    | .install s d _ => match d.val with
      | .relations _ ms rs =>
        if s.path == [name] then some (ms.map (·.name.val), rs.length, (Reconstruction.Whole.operands d.val).length)
        else none
      | _ => none
    | _ => none

private def trial (ss : Sources) : Check Nat := do
  let t := Surface.Target.isabelle
  let fs ← parseSources ss
  let paths := ss.map Prod.fst
  match Standard.prepare t fs (profile := Supplements.profile t paths) with
  | .error e => .error e
  | .ok p =>
    let cfg := PPC.setup paths p
    let search := Recursion.Spine.Search.extend cfg.prepared (PPC.component paths p) (PPC.patterns paths p)
    let types := PPC.types paths p
    let hooks : Hooks (some (PPCRules.configured p paths)) cfg.prepared.types :=
      (search.combine types rfl).hooks
    if lists : "library/list_extra.lem" ∈ paths then
      let checked := covered (PPCRules.owns p lists) (PPCRules.Acknowledge.inspect hooks)
      let (n, rows) ← (linkSourcesWith _ _ checked ss).map fun d =>
        (d.development.order.length, counts d.development.files.jobs)
      unless rows "MachineDefStorageSubsystem" == [(["ssmachine_trans"], 12, 84)] &&
          rows "MachineDefThreadSubsystem" == [(["thread_trans"], 11, 88)] &&
          rows "MachineDefSystem" == [(["ssmachine_multitrans"], 2, 12), (["system_trans"], 1, 4),
            (["system_trans_label"], 1, 5), (["system_multitrans"], 2, 8), (["system_label_trans"], 20, 100)] do
        reject default "unexpected PPC relation schedule or operand count"
      return n
    else reject default "expected the List_extra supplement"

end Silmaril.Logic.Lem.Tests

open Silmaril.Logic.Lem.Tests in
public def main (args : List String) : IO Unit := do
  let dir :: paths := args | throw (IO.userError "expected checkout and paths")
  let ss ← paths.mapM fun (path : String) => do pure (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  let source := "examples/ppcmem-model/machineDefThreadSubsystem.lem"
  let start := "let accept_sync_barrier_ack_cand t br = "
  let changed := ss.map fun (name, text) =>
    (name, if name == source then text.replace (start ++ "true") (start ++ "false") else text)
  if changed == ss then throw (IO.userError "unchanged control")
  let control := Task.spawn fun _ => trial changed
  match trial ss with
  | .error e => throw (IO.userError (toString e))
  | .ok n =>
    unless n == 37 do throw (IO.userError s!"Unexpected import count {n}")
    IO.println s!"Linked {n} original modules under PPCRules.configured and checked the acknowledgement"
    IO.println "Aligned 301 original operands of 49 rules in seven PPC groups with pinned input laws"
  match control.get with
  | .error e =>
    unless e.span.start.file == source && e.span.start.line == 798 &&
        e.message == "different Thread acknowledgement guard" do throw (IO.userError (toString e))
    IO.println s!"Rejected the changed candidate at {e}"
  | .ok _ => throw (IO.userError "accepted the false candidate")
