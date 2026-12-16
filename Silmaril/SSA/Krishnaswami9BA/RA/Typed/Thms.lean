module

public import Silmaril.SSA.Krishnaswami9BA.RA.Typed.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Typed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

section Sem

variable {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-! ## For a term -/

/-- `Γ | k : L ⊨ r : P` in the RA model exactly if in the SC model. -/
theorem rValidReg_iff9BA {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidReg9BA L r P :=
  proof_rValidReg_iff9BA R

/-- `Γ | k : L ⊨ t : M` in the RA model exactly if in the SC model. -/
theorem rValidLab_iff9BA {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLab9BA L t M :=
  proof_rValidLab_iff9BA R

/-- `Γ | k : L ⊨↓ r : P` in the RA model exactly if in the SC model. -/
theorem rValidRegT_iff9BA {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidRegT9BA L r P :=
  proof_rValidRegT_iff9BA R

/-- `Γ | k : L ⊨↓ t : M` in the RA model exactly if in the SC model. -/
theorem rValidLabT_iff9BA {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLabT9BA L t M :=
  proof_rValidLabT_iff9BA R

end Sem

variable {𝓔 : CEffAlg9BA T}

/-- The safety clause of a judgement holds in the RA model exactly if it holds in the SC model. -/
theorem CJudg9BA.rSafe_iff (j : CJudg9BA T 𝓔) : CJudg9BA.RSafe R j ↔ j.Safe :=
  CJudg9BA.proof_rSafe_iff R j

/-- A judgement that has its meaning in the SC model is valid in the RA model. -/
theorem CJudg9BA.Sem.rSafe {E : Bool → EqSemD16 T} {Es : EffSemD16 I} {j : CJudg9BA T 𝓔}
    (h : j.Sem E Es) : CJudg9BA.RSafe R j :=
  (CJudg9BA.rSafe_iff R j).2 h.valid.1

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- **(RA-T1)**: a judgement derivable with the rules `Rl` is valid in the RA model: every typing
rule is sound for RA-safety.  The hypotheses are those of `CDerOn.sound`, but for the four on the
machine of the model, which the RA machine gives (`RA/GhostBase.lean`, `Over.sc_w1`). -/
theorem CDerOn9BA.sound_ra (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens9BA Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat9BA Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound9BA Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax Rl j) : CJudg9BA.RSafe R j :=
  (CDerOn9BA.sound E (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R) hSg hG hLaw hK hDet hU hUN h).rSafe R

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- A judgement of the standard model that has its meaning is valid for the RA machine with the
ghost step, `overT 𝔸`. -/
theorem rSafe_overT9BA {𝓔 : CEffAlg9BA (Std.thrD16 𝔸)} {E : Bool → EqSemD16 (Std.thrD16 𝔸)}
    {Es : EffSemD16 (Std.modelD16 𝔸)} {j : CJudg9BA (Std.thrD16 𝔸) 𝓔} (h : j.Sem E Es) :
    CJudg9BA.RSafe (overT 𝔸) j :=
  h.rSafe (overT 𝔸)

/-- **(RA-T1) at the standard model**: a judgement derivable from the specifications of the
standard actions is valid for `overT 𝔸`. -/
theorem sound_ra_std9BA {𝓔 : CEffAlg9BA (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)}
    (E : Bool → EqSemD16 (Std.thrD16 𝔸)) {Es : EffSemD16 (Std.modelD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}
    (hG : EffGens9BA Es (Std.specsD16 𝔸) 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat9BA Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound9BA Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg9BA (Std.thrD16 𝔸) 𝓔} (h : CDerOn9BA (Std.specsD16 𝔸) 𝓔 Ax Rl j) :
    CJudg9BA.RSafe (overT 𝔸) j :=
  CDerOn9BA.sound_ra (overT 𝔸) E Std.specs_validD16
    hG hLaw hK hDet hU hUN h

end RAV

end SSA
