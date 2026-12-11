module

import tests.lem.standard.Supplements
import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
meta import tests.lem.standard.Supplements
meta import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms

/-! # Check the unused comparison in the complete MachineDefTypes source

The library imports are intact. MachineDefUtils and MachineDefValue are slices.
-/

namespace Silmaril.Logic.Lem.Tests.SignatureImports
open Elaboration Unavailable Tests.Supplements

private def path : Key := ["MachineDefTypes"]
private def name := "compare_instruction_instance"
private def sig : Signature :=
  let a := Library.Scalar.atom path "instruction_instance"
  ⟨[], a.arr (a.arr (Library.Scalar.atom ["Basic_classes"] "ordering"))⟩

private def traced {r D} (hooks : Hooks (some r) D) (ss : Sources) : Prop :=
  ∃ b, linkSourcesWith r D hooks ss = .ok b ∧
    Signatures.Absent b.development path name sig

private def verify {r D} (hooks : Hooks (some r) D) (ss : Sources) (client : Surface.File) :
    Check (PLift (traced hooks ss)) :=
  match linked : linkSourcesWith r D hooks ss with
  | .error e => .error e
  | .ok b =>
    if h : b.development.files.jobs.any (Signatures.issued path name sig) then
      match linkAfter hooks b.development [client] with
      | .ok _ => reject default "accepted a use of the unimplemented comparison"
      | .error err =>
        if err.span.start.file == client.filename && err.span.start.line == 2 &&
            err.message.contains "unavailable on the selected target" && err.message.contains name then
          .ok ⟨b, linked, Signatures.absent b.development h (linkSourcesWith_separated linked)⟩
        else .error err
    else reject default "different comparison signature or source block"

private def run (t : Surface.Target) (ss : Sources) (client : Surface.File) : Check Unit :=
  match parseSources ss with
  | .error e => .error e
  | .ok fs =>
    let paths := ss.map Prod.fst
    match Standard.prepare t fs (profile := profile t paths) with
    | .error e => .error e
    | .ok p =>
      let cfg := setup (extras t paths) guarded t p
      let base := composable (extras t paths) guarded t p
      let both := base.adapter.combine (Signatures.adapter t path cfg.prepared.types) cfg.incl.rules.1.symm
      (verify both.hooks ss client).map fun _ => ()

end Silmaril.Logic.Lem.Tests.SignatureImports

open Silmaril.Logic.Lem.Tests.SignatureImports in
public def main (args : List String) : IO Unit := do
  let root :: paths := args | throw (IO.userError "expected directory and paths")
  let ss ← paths.mapM fun (path : String) => do pure (path, ← IO.FS.readFile (System.FilePath.mk root / path))
  let path := "limited/client.lem"
  let text ← IO.FS.readFile (System.FilePath.mk root / path)
  let .ok client := Silmaril.Logic.Lem.Surface.parseFileNamed path text
    | throw (IO.userError "cannot parse importing client")
  let tasks : Array (String × Task _) :=
    #[("HOL4", .hol), ("Isabelle", .isabelle)].map fun (n, t) => (n, Task.spawn fun _ => run t ss client)
  for (n, task) in tasks do
    match task.get with
    | .error e => throw (IO.userError (toString e))
    | .ok _ => IO.println s!"{n} retained only the comparison signature in {ss.length} inputs with two PPC slices"
