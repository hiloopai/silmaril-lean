module

public import Silmaril.Cerberus.Bmc.InitializedFile.Entry.Defs
public import Silmaril.Cerberus.Bmc.InitializedModelReadout.Defs
import Silmaril.Cerberus.Bmc.InitializedModelReadout.Thms
import Silmaril.Proofs.Cerberus.Bmc.InitializedFile.Entry.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedFile.Entry

open Core Core.Dynamics CoreVariadic Preexec InitializedPointers
open InitializedGuardReadout (Collects ordinaryIds)
open InitializedThreads (Flags observations)
open Silmaril.Logic.Smt

variable {σ a : Type} {M : MemoryModel} {file : File M BaseType a} {fn : Sym}
  {keys : CoreDirectData.InputKeys} {observe : Observations} {ambient : Env} {target : TargetInt}

/-- Install the actual binder at its key and preserve every other lookup. -/
theorem lookup (out : Compiled σ file fn keys observe) (ambient : Env) (s : Sym) :
    (environment out ambient).lookup s =
      if s.key = out.source.binder.key then some (argument out) else ambient.lookup s :=
  Proofs.Cerberus.Bmc.InitializedFile.Entry.lookup out ambient s

/-- The singleton parameter/argument zip comes from the actual selected
procedure, not an independently supplied binder list. -/
theorem declaration_bindings (out : Compiled σ file fn keys observe) (ambient : Env) :
    ∃ (loc : Loc) (marker : Option Nat) (result : BaseType) (params : List (Sym × BaseType)),
      file.funs.lookup fn = some (.procedure loc marker result params out.source.body) ∧
      environment out ambient = extendEnv ((params.map Prod.fst).zip [argument out]) ambient :=
  Proofs.Cerberus.Bmc.InitializedFile.Entry.declaration_bindings out ambient

/-- If an untyped Dynamics program has this singleton declaration and no
stdlib override at the selected key, its actual call resolver produces the
same binding list. No relation between the typed and untyped bodies is
asserted; this does not execute a call or justify erasure. -/
theorem procedure_body (out : Compiled σ file fn keys observe) (program : Program) (body : EE)
    (loc : Loc) (marker : Option Nat) (result : BaseType)
    (hs : program.stdlib.lookup fn = none)
    (hd : program.funs.lookup fn = some (.procedure loc marker result
      [(out.source.binder, out.source.parameter.type)] body)) :
    procedureBody program fn [argument out] = .ok (body, [(out.source.binder, argument out)]) :=
  Proofs.Cerberus.Bmc.InitializedFile.Entry.procedure_body out program body loc marker result hs hd

/-- The installed constructor reads back as the initializer's full observed
pointer, not just its numeric base. -/
theorem parameter_snapshot (out : Compiled σ file fn keys observe) (ambient : Env) :
    InitializedPointerEnv.snapshot (environment out ambient) out.source.binder.key =
      some (.objectPointer (initializerFields out.profile.row)) :=
  Proofs.Cerberus.Bmc.InitializedFile.Entry.parameter_snapshot out ambient

/-- Binding the parameter discharges only the constructor equation. The
byte-size and all ordinary occurrence checks remain necessary. -/
theorem project_iff (out : Compiled σ file fn keys observe) (ambient : Env) (target : TargetInt) :
    (Entry.project out ambient target).isSome = true ↔
      target.bytes = out.profile.row.input.byteSize ∧
        ∀ i, (atVertex out.profile (InitializedPointerEnv.snapshot (environment out ambient)) i).isSome = true :=
  Proofs.Cerberus.Bmc.InitializedFile.Entry.project_iff out ambient target

theorem prepare_iff (ambient : Env) (target : TargetInt) :
    (prepare σ file fn keys observe ambient target).isSome = true ↔
      ∃ out, compile σ file fn keys observe = some out ∧ (Entry.project out ambient target).isSome = true :=
  Proofs.Cerberus.Bmc.InitializedFile.Entry.prepare_iff ambient target

/-- Same-model extraction and lexical readout on the prepared typed file.
`program` is a separate untyped input to pure evaluation; no whole-file
erasure or runtime startup is assumed. The readout starts in the singleton
parameter extension, not a separately supplied post-binding environment. -/
theorem Prepared.extract_readout {file : File Codec.wireModel BaseType a}
    (entry : Prepared σ file fn keys observe ambient target) (v : σ)
    (flags : Flags entry.compiled.profile) (s : Script) (hs : entry.script v flags = some s)
    (ρ : Model) (hm : s.Holds ρ) (display : Bool) (program : Program) :
    let p := entry.compiled.profile
    ∃ loc, p.location (observations entry.pointers flags) = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ)
        (view : GenericExtraction.ExecutionView) (enriched : List InitializedReport.Row),
        let w := WitnessSmt.decode ρ hr
        let values := ScalarRfScript.decodeValues _ ρ
        let obs := observations entry.pointers flags
        let x := p.fixed v obs loc
        let candidate := (p.decodedMetadata v obs loc values).candidate w
        WitnessSmt.Represents ρ w ∧ p.Bounded v obs loc w values ∧
          GenericExtraction.extract p.metadata.preexec v candidate display = .ok (.execution view) ∧
          InitializedReport.decodeRows entry.pointers flags v ρ hr display = some enriched ∧
          enriched.map InitializedReport.Row.erase = view.preexec.actions ∧
          InitializedModelReadout.MotifsAgree p v x.active w values ∧
          (∃ n, ∀ fuel, n ≤ fuel → Collects program fuel (InitializedModelReadout.cells p x.active values)
            (environment entry.compiled ambient) [] entry.compiled.source.body (ordinaryIds p v)) ∧
          enriched.map InitializedReport.Row.erase = GenericExtraction.projectedActions p.metadata.preexec v candidate display ∧
          ∀ row ∈ enriched, row.erase.id ∈ ordinaryIds p v :=
  InitializedModelReadout.extract_readout entry.pointers flags v s hs ρ hm display program

end Silmaril.Cerberus.Bmc.InitializedFile.Entry
