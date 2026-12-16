module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.LocksetRuns.Safety

/-!
# Safety of guarded typings without interpreting effects

New Silmaril extension of Neel Krishnaswami's generic B5a theorem in
`ssa-v2`, `Generic/Calculus/Conc/SafetySound.lean` at `e12336bd`.
-/

public section

namespace SSA.LocksetRuns

open Designated.Ref
open scoped ProdAlg
open Lockset.Ref.CJudg (TySafeIn)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}
  {G : Specified.Ref.OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop} {j : CJudg T 𝓔}

/-- Effect equality preserves the safety of the left typing. This extends B5a
to both equality rules for any operation family and any moded safety relation. -/
theorem safeIn_step (𝒮 : Specified.Ref.Safety.Moded T G) {X : CJudg T 𝓔 → Prop}
    {c : Ref.CRuleD16} (hr : c ≠ .roInv) (hx : ∀ k, X k → TySafeIn 𝒮 k)
    (h : Lockset.Ref.CStep G 𝓔 Ax X c j) : TySafeIn 𝒮 j :=
  Proofs.safeIn_step 𝒮 hr hx h

/-- Only the typing rule for read-only invariance is disabled. Equations
carry no conclusion and no effect transfer or SC machine is required. -/
theorem safeIn_of_no_roInv (𝒮 : Specified.Ref.Safety.Moded T G) (off : ¬ R false .roInv)
    (h : Lockset.Ref.CDerOn G 𝓔 Ax R j) : TySafeIn 𝒮 j :=
  Proofs.safeIn_of_no_roInv 𝒮 off h

end SSA.LocksetRuns
