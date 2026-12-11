module

import tests.lem.standard.Supplements
import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
meta import tests.lem.standard.Supplements
meta import Silmaril.Logic.Lem.Shallow.Defs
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

private def extra := "limited/machineDefAxiomaticCore.lem"

private def axiomatic {t reg w files} (b : Build t reg w files) : Bool :=
  let owner := "MachineDefAxiomaticCore"
  let names := ["thread_of_axiomatic_instruction", "ioid_of_axiomatic_instruction", "restrict_relation_set",
    "restrict_axiomatic_candidate_execution", "de_other", "is_read", "is_write", "is_isync",
    "ctrlisync_of", "ctrlRW_of", "de_isync"]
  let a := Core.Ty.param (0 : Fin 1)
  let r := Sugar.Sets.ty (.prod a a)
  let filter : Core.Scheme := ⟨1, .arr .bool (.arr r (.arr (Sugar.Sets.ty a) r))⟩
  (Shallow.value? b [owner, "restrict_relation_set"] filter).isSome && names.all fun n =>
    let k := [owner, n]
    ((publicNames b.exports).resolve default k).toOption.map Subtype.val == some k &&
      (b.world.lookup k).isSome && (b.world.bodyAt k).isSome

-- Check the original two lines under the preceding library, and two
-- ill-typed endpoint projections. Each client starts in the same world.
private def endpoints {r D prev} (hooks : Hooks (some r) D) (b : DevelopmentWith r D prev)
    (inputs : List Surface.File) : Check Unit := do
  let [c, cyclic, regrouped] := inputs | reject default "missing endpoint probes"
  let k := ["Compose", "compose"]
  let rel := fun (i j : Fin 3) => Sugar.Sets.ty (.prod (.param i) (.param j))
  let eqType := Library.Collections.eqType.dict (.param (1 : Fin 3))
  let ty := (rel 0 1).arr ((rel 1 2).arr (rel 0 2))
  let signature : Core.Scheme := ⟨3, eqType.arr (.arr .bool (.arr .bool ty))⟩
  let ok ← (linkAfter hooks b [c]).map fun after =>
    (Shallow.value? after k signature).isSome && (after.world.bodyAt k).isSome
  unless ok do
    reject default "different composition scheme or missing body"
  for f in [cyclic, regrouped] do
    match linkAfter hooks b [f] with
    | .ok _ => reject default "accepted an ill-typed projected endpoint"
    | .error e =>
      unless e.span.start.file == f.filename && e.span.start.line >= 2 do throw e

private def traced {r D} (hooks : Hooks (some r) D) (ss : Sources) : Prop :=
  ∃ b, linkSourcesWith r D hooks ss = .ok b ∧
    Signatures.Absent b.development path name sig

private def verify {r D} (hooks : Hooks (some r) D) (ss : Sources) (client : Surface.File) (probes : List Surface.File) :
    Check (PLift (traced hooks ss)) :=
  match linked : linkSourcesWith r D hooks ss with
  | .error e => .error e
  | .ok b => do
    if ss.any (fun f => f.1 == extra) then
      unless axiomatic b.development do reject default "incorrect filter scheme or missing AxiomaticCore body"
      endpoints hooks b.development probes
    if h : b.development.files.jobs.any (Signatures.issued path name sig) then
      match linkAfter hooks b.development [client] with
      | .ok _ => reject default "accepted a use of the unimplemented comparison"
      | .error err =>
        if err.span.start.file == client.filename && err.span.start.line == 2 &&
            err.message.contains "unavailable on the selected target" && err.message.contains name then
          .ok ⟨b, linked, Signatures.absent b.development h (linkSourcesWith_separated linked)⟩
        else .error err
    else reject default "different comparison signature or source block"

private def run (t : Surface.Target) (ss : Sources) (client : Surface.File) (probes : List Surface.File) : Check Unit :=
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
      (verify both.hooks ss client probes).map fun _ => ()

end Silmaril.Logic.Lem.Tests.SignatureImports

open Silmaril.Logic.Lem.Tests.SignatureImports in
public def main (args : List String) : IO Unit := do
  let root :: paths := args | throw (IO.userError "expected directory and paths")
  let ss ← paths.mapM fun (path : String) => do pure (path, ← IO.FS.readFile (System.FilePath.mk root / path))
  let probe := fun (stem : String) => do
    let path := "limited/" ++ stem ++ ".lem"
    let text ← IO.FS.readFile (System.FilePath.mk root / path)
    let .ok f := Silmaril.Logic.Lem.Surface.parseFileNamed path text
      | throw (IO.userError s!"cannot parse importing client {path}")
    pure f
  let client ← probe "client"
  let probes ← (if paths.contains extra then ["compose", "cyclic", "regrouped"] else []).mapM probe
  let tasks : Array (String × Task _) :=
    #[("HOL4", .hol), ("Isabelle", .isabelle)].map fun (n, t) => (n, Task.spawn fun _ => run t ss client probes)
  for (n, task) in tasks do
    match task.get with
    | .error e => throw (IO.userError (toString e))
    | .ok _ =>
      IO.println s!"{n} retained only the comparison signature in {ss.length} inputs with two PPC slices"
      if paths.contains extra then
        IO.println s!"{n} checked all 11 named AxiomaticCore bodies, the filter scheme and three composition clients"
