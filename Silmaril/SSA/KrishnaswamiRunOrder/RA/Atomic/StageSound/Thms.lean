module

public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Atomic.StageSound.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.RA.SafetyInst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageSound.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting _root_.SSA.Designated.RAV.Atomic

open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}

/-- **A region typed in the calculus of the stage is valid in the relation of the stage**, if it
is derivable without `ro-inv` and `eq-effect`. -/
theorem CDerOn.reg_valid_stage (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ L r P ε)) : (aPart T app).ValidReg L r P := by
  have h0 := CDerOn.reg_validIn (aSafety T app happ) hRo hR hR' h
  cases μ <;> exact h0

/-- **A label term typed in the calculus of the stage is valid in the relation of the stage**, at
each exit. -/
theorem CDerOn.lab_valid_stage (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l k : sig.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.lab μ L t M)) : (aPart T app).ValidLab L t M := by
  have h0 := CDerOn.lab_validIn (aSafety T app happ) hRo hR hR' h
  cases μ <;> exact h0

/-- **The closed statement for the calculus of the stage, on runs.**  A closed program typed over
the specifications of the stage, by a derivation without `ro-inv` and `eq-effect`, has the triple
of the RA pool on the machine of the stage with the ghost step (`aPart_run_triple`). -/
theorem CDerOn.run_triple_atomic [Nonempty T.Fml] (hRo : ¬ Rl false .roInv)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty}
    {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (aSpecs T app happ) 𝓔 Ax Rl (.reg μ (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, ((((h, emp), emp), Obs.obs ⊤ ∅) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈
      P.sat (PUnit.unit : (interp 𝔸 Fam).env [])) :
    RPoolTripleV (machW 𝔸 Fam)
      (St.init (Tree.forget (r.den (PUnit.unit : (interp 𝔸 Fam).env []))))
      ((over 𝔸).upPre Pre) (plusW (exitQ Q (Obs.obs ⊤ ∅))) :=
  aPart_run_triple (CDerOn.reg_valid_stage hRo hR hR' h) hPre

section Inst

variable {𝓔 : CEffAlg (iThr 𝔸)} {Ax : CAx (iThr 𝔸)}

/-- A region typed in the calculus of the stage at the instance is valid in the relation of the
stage at the instance. -/
theorem CDerOn.reg_valid_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} {μ : Mode}
    {L : LTyR (iThr 𝔸).parts Γ l} {r : CTm (iThr 𝔸) Γ ξ l .reg} {P : CAssn (iThr 𝔸) Γ}
    {ε : 𝓔.E Γ}
    (h : CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.reg μ L r P ε)) :
    (aPart (iThr 𝔸) Counting.iapp).ValidReg L r P :=
  CDerOn.reg_valid_stage hRo hR hR' h

/-- A label term typed in the calculus of the stage at the instance is valid in the relation of
the stage at the instance. -/
theorem CDerOn.lab_valid_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {Γ : Ctx sig} {ξ : Comp Γ} {l k : sig.LTy} {μ : Mode}
    {L : LTyR (iThr 𝔸).parts Γ l} {t : CTm (iThr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (iThr 𝔸).parts Γ k}
    (h : CDerOn (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) 𝓔 Ax Rl (.lab μ L t M)) :
    (aPart (iThr 𝔸) Counting.iapp).ValidLab L t M :=
  CDerOn.lab_valid_stage hRo hR hR' h

/-- The closed statement for the calculus of the stage, at the instance. -/
theorem CDerOn.run_triple_inst (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab) {μ : Mode} {A : sig.Ty} {Q : CAssn (iThr 𝔸) [A]} {φ : Fx}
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

end SSA.RunOrder
