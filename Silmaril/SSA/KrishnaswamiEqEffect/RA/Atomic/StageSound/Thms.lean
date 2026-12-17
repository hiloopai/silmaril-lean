module

public import Silmaril.SSA.KrishnaswamiEqEffect.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Atomic.StageSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.StageEff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Atomic/StageSound.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open _root_.SSA.Designated.RAV.Atomic _root_.SSA.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : Vff77e904.Ref.CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

theorem CDerOn.reg_valid_stage (hRo : ¬ Rl false .roInv) (hR : ∀ b, ¬ Rl b .eqEffectReg)
    (hR' : ∀ b, ¬ Rl b .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ L r P ε)) : (aPart T app).ValidReg L r P := by
  have h0 := CDerOn.reg_validIn (aSafety T app happ) hRo hR hR' h
  cases μ <;> exact h0

theorem CDerOn.lab_valid_stage (hRo : ¬ Rl false .roInv) (hR : ∀ b, ¬ Rl b .eqEffectReg)
    (hR' : ∀ b, ¬ Rl b .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l k : sig.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.lab μ L t M)) : (aPart T app).ValidLab L t M := by
  have h0 := CDerOn.lab_validIn (aSafety T app happ) hRo hR hR' h
  cases μ <;> exact h0

theorem CDerOn.run_triple_atomic [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (machW 𝔸 Fam)
      (St.init (Tree.forget (r.den (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  aPart_run_triple (CDerOn.reg_valid_stage hRo hR hR' h) hPre

section Inst

variable {𝓔 : Vff77e904.Ref.CEffAlg (iThr 𝔸)} {Ax : CAx (iThr 𝔸)}

theorem CDerOn.reg_valid_inst (hRo : ¬ Rl false .roInv) (hR : ∀ b, ¬ Rl b .eqEffectReg)
    (hR' : ∀ b, ¬ Rl b .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} {μ : Mode}
    {L : LTyR (iThr 𝔸).parts Γ l} {r : CTm (iThr 𝔸) Γ ξ l .reg} {P : CAssn (iThr 𝔸) Γ}
    {ε : 𝓔.E Γ}
    (h : CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.reg μ L r P ε)) :
    (aPart (iThr 𝔸) Counting.iapp).ValidReg L r P :=
  CDerOn.reg_valid_stage hRo hR hR' h

theorem CDerOn.lab_valid_inst (hRo : ¬ Rl false .roInv) (hR : ∀ b, ¬ Rl b .eqEffectReg)
    (hR' : ∀ b, ¬ Rl b .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l k : sig.LTy} {μ : Mode}
    {L : LTyR (iThr 𝔸).parts Γ l} {t : CTm (iThr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (iThr 𝔸).parts Γ k}
    (h : CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.lab μ L t M)) :
    (aPart (iThr 𝔸) Counting.iapp).ValidLab L t M :=
  CDerOn.lab_valid_stage hRo hR hR' h

theorem CDerOn.run_triple_inst (hRo : ¬ Rl false .roInv) (hR : ∀ b, ¬ Rl b .eqEffectReg)
    (hR' : ∀ b, ¬ Rl b .eqEffectLab) {μ : Mode} {A : sig.Ty} {Q : CAssn (iThr 𝔸) [A]} {φ : Fx}
    {P : CAssn (iThr 𝔸) []} {r : CTm (iThr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre,
      ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (iThr 𝔸).Fml) ∈
        P.sat (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env [])) :
    RPoolTripleV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (r.den (PUnit.unit : (interp 𝔸 (Counting.IFam 𝔸)).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_atomic hRo hR hR' h hPre

end Inst

end RAV.Atomic

end SSA.Va743ddf4
