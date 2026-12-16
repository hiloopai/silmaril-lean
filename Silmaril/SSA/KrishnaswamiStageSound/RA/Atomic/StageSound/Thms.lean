module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageSound.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

open _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

/-- **A region typed in the calculus of the stage is valid in the relation of the stage**, if it
is derivable without `ro-inv` and `eq-effect`. -/
theorem CDerOn.reg_valid_stage (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ L r P ε)) : (aPart T app).ValidReg L r P := by
  have h0 := SSA.Lockset.Ref.CDerOn.reg_validIn (aSafety T app happ) hRo hR hR' h
  cases μ <;> exact h0

/-- **A label term typed in the calculus of the stage is valid in the relation of the stage**, at
each exit. -/
theorem CDerOn.lab_valid_stage (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l k : sig.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.lab μ L t M)) : (aPart T app).ValidLab L t M := by
  have h0 := SSA.Lockset.Ref.CDerOn.lab_validIn (aSafety T app happ) hRo hR hR' h
  cases μ <;> exact h0

section Inst

variable {𝓔 : CEffAlg (iThr 𝔸)} {Ax : CAx (iThr 𝔸)}

/-- A region typed in the calculus of the stage at the instance is valid in the relation of the
stage at the instance. -/
theorem CDerOn.reg_valid_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} {μ : Mode}
    {L : LTyR (iThr 𝔸).parts Γ l} {r : CTm (iThr 𝔸) Γ ξ l .reg} {P : CAssn (iThr 𝔸) Γ}
    {ε : 𝓔.E Γ}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.reg μ L r P ε)) :
    (aPart (iThr 𝔸) Counting.iapp).ValidReg L r P :=
  CDerOn.reg_valid_stage hRo hR hR' h

/-- A label term typed in the calculus of the stage at the instance is valid in the relation of
the stage at the instance. -/
theorem CDerOn.lab_valid_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l k : sig.LTy} {μ : Mode}
    {L : LTyR (iThr 𝔸).parts Γ l} {t : CTm (iThr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (iThr 𝔸).parts Γ k}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.lab μ L t M)) :
    (aPart (iThr 𝔸) Counting.iapp).ValidLab L t M :=
  CDerOn.lab_valid_stage hRo hR hR' h

end Inst

end RAV.Atomic

end SSA.Designated
