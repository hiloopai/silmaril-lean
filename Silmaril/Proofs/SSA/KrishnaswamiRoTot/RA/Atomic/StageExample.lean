module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Comparison.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.Atomic.StageEraseRun.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.Atomic.StageExample.Thms

/-!
# Transport of the CAS derivation by rule name

[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/Atomic/StageExample.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open _root_.SSA.Designated.RAV.Atomic _root_.SSA.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Designated.Ref.CAx (iThr 𝔸)}

theorem proof_casOnce_der (μ : Mode) :
    CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) (Vff77e904.RAV.Atomic.aEff (iThr 𝔸)) Ax (fun _ => CRule.NoRoInv)
      (.reg μ (.arr (.sum (.base SSA.Std.SBase.val) .unit) postC Fx.one) casOnce
        (Designated.Ref.obsA (iThr 𝔸) [] ⊤ ∅) effC) :=
  CDerOn.ofPrevious ((Va743ddf4.RAV.Atomic.casOnce_der μ).mono fun _ c hc => by
    obtain ⟨_, _, _⟩ := hc
    cases c <;> first | exact ⟨by decide, by decide, by decide, by decide⟩ | contradiction)


end
end RAV.Atomic
end SSA.V029ee33c
