module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedLifetime.Correspondence

public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime

open Core Core.Dynamics GlobalScalarInit

theorem singletonIntersects_iff (head kill : InitializedPointers.ObjectFields) :
    singletonIntersects head kill = true ↔
      ∃ id : Int, id ∈ [head.provenance] ∧ id ∈ [kill.provenance] := by
  simp [singletonIntersects]

/-- Connect a supported clause to the existing evaluator of the actual global
load operand and of the supplied Kill's symbol, without simulating the Kill. -/
theorem checkPair_iff_eval {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}
    (p : BodyRead.Prepared file conversion fn o ambient) (obs : PairFacts)
    (killEnv : Env) (killOperand : Sym) (program : Program) (fuel : Nat) (b : Bool) :
    checkPair p obs killEnv killOperand = some b ↔
      ∃ (binds : Bindings) (k : InitializedPointers.ObjectFields),
        matchPattern p.load.pattern (BodyRead.value p.global) = some binds ∧
        evalUpdate ∅ (fuel + 1) program (.mk p.load.pointerAnn () (.sym p.load.pointer))
          (extendEnv binds (BodyRead.entryEnv p.global ambient)) = .ok (BodyRead.value p.global) ∧
        evalUpdate ∅ (fuel + 1) program (InitializedPointerEnv.symbolOperand killOperand) killEnv =
          .ok (.object (.pointer (.allocated k.provenance k.address.index))) ∧
        (b = true ↔
          (obs.loadGuard = true ∧ obs.killGuard = true ∧ p.id ≠ obs.id ∧ obs.beforeKill = false →
            (BodyRead.fields p.global).provenance ≠ k.provenance)) :=
  Proofs.Cerberus.Bmc.InitializedLifetime.checkPair_iff_eval p obs killEnv killOperand program fuel b

end Silmaril.Cerberus.Bmc.InitializedLifetime
