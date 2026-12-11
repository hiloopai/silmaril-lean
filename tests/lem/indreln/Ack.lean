module
import tests.lem.indreln.Acknowledge
meta import tests.lem.indreln.Acknowledge
import tests.lem.indreln.Transitions
meta import tests.lem.indreln.Transitions
import tests.lem.examples.PPC
meta import tests.lem.examples.PPC

/-! # The acknowledgement clause in the original Isabelle System imports -/

namespace Silmaril.Logic.Lem.Tests
open Elaboration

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
    (linkSourcesWith _ _ (PPCRules.Acknowledge.inspect hooks) ss).map fun d =>
      d.development.order.length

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
  match control.get with
  | .error e =>
    unless e.span.start.file == source && e.span.start.line == 798 &&
        e.message == "different Thread acknowledgement guard" do throw (IO.userError (toString e))
    IO.println s!"Rejected the changed candidate at {e}"
  | .ok _ => throw (IO.userError "accepted the false candidate")
