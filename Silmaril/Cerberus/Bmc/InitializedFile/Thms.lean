module

public import Silmaril.Cerberus.Bmc.InitializedFile.Defs
public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Defs
import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Thms
import Silmaril.Proofs.Cerberus.Bmc.InitializedFile.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedFile

open Core CoreVariadic

variable {σ a : Type} {M : MemoryModel} {file : File M BaseType a} {fn : Sym}
  {keys : CoreDirectData.InputKeys} {observe : Observations}

/-- The selection is precisely the matching singleton procedure and `funInfo`
entry in the normal-convention, global-free typed file. -/
theorem select_iff (source : Selection M a) : select file fn = some source ↔ Matches file fn source :=
  Proofs.Cerberus.Bmc.InitializedFile.select_iff source

theorem select_none_iff : select file fn = none ↔ ∀ source, ¬ Matches file fn source :=
  Proofs.Cerberus.Bmc.InitializedFile.select_none_iff

/-- Changing a lookup symbol's description without changing its key does
not change either lookup or the selected procedure. -/
theorem select_key (f : File M BaseType a) {x y : Sym} (h : x.key = y.key) : select f x = select f y :=
  Proofs.Cerberus.Bmc.InitializedFile.select_key f h

/-- A successful file compile is exactly the old initialized profile on the
selected declaration's original body and annotated parameter. -/
theorem compile_profile_iff (out : Compiled σ file fn keys observe) : compile σ file fn keys observe = some out ↔
    InitializedCandidate.compile σ out.source.parameter (observe out.source.parameter) keys out.source.body =
      some out.profile :=
  Proofs.Cerberus.Bmc.InitializedFile.compile_profile_iff out

theorem compile_accepts_iff : (compile σ file fn keys observe).isSome = true ↔
    ∃ source, Matches file fn source ∧ (generateDirect (σ := σ) keys source.body).isSome = true :=
  Proofs.Cerberus.Bmc.InitializedFile.compile_accepts_iff

theorem compile_none_iff : compile σ file fn keys observe = none ↔
    ∀ source, Matches file fn source → generateDirect (σ := σ) keys source.body = none :=
  Proofs.Cerberus.Bmc.InitializedFile.compile_none_iff

theorem Compiled.selects (out : Compiled σ file fn keys observe) : Matches file fn out.source :=
  (select_iff out.source).mp out.checked

open Core.Dynamics InitializedGuardReadout in
/-- The lexical theorem applies to the exact selected file body; there is
no second lookup, body rewrite, or assumption about incoming Booleans. -/
theorem Compiled.readout {file : File Codec.wireModel BaseType a} (out : Compiled σ file fn keys observe) :
    ∃ n, ∀ (program : Program) (env : Env) (v : σ) (fuel : Nat) (cells : ReadCells), n ≤ fuel →
      Ready cells (DirectScalarCandidate.sequenceSites [] out.source.body) (ordinaryIds out.profile v) →
      Collects program fuel cells env [] out.source.body (ordinaryIds out.profile v) :=
  InitializedGuardReadout.readout_of_ready out.profile

end Silmaril.Cerberus.Bmc.InitializedFile
