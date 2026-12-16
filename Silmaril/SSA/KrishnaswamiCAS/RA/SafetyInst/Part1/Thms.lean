module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyInst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.SafetyInst.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

/-- **(RA-C) for validity**: a tree is valid in the RA relation of the partial mode exactly if it
is valid in the SC one.  From RA to SC the RA holding is the lift of the SC part. -/
theorem raPart_validAt_iff :
    (raPart R T).ValidAt Post s c A ↔ (scPart T).ValidAt Post s c A :=
  proof_raPart_validAt_iff

/-- A tree is valid in the RA relation of the total mode exactly if it is valid in the SC one. -/
theorem raTot_validAt_iff : (raTot R T).ValidAt Post s c A ↔ (scTot T).ValidAt Post s c A :=
  (raSect R T).validAt

section

variable (R) {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- **The moded safety relation of RA.** -/
noncomputable def raSafety : Safety.Moded T Sg where
  rel
    | .part => raSafetyPart R hSg
    | .tot => raSafetyTot R hSg
  forget := fun {_ Post s c A} h =>
    raPart_validAt_iff.2
      (scTot_forget (raTot_validAt_iff.1 (show (raTot R T).ValidAt Post s c A from h)))

variable {𝓔 : CEffAlg9BA T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- (RA-C) for a region, in the partial mode. -/
theorem raPart_validReg_sc {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    (raPart R T).ValidReg L r P ↔ CValidReg9BA L r P :=
  show (∀ γ, (raPart R T).ValidAt (L.at γ) (supp γ) (r.den γ) (P.sat γ)) ↔
    ∀ γ, (scPart T).ValidAt (L.at γ) (supp γ) (r.den γ) (P.sat γ) from
  forall_congr' fun _ => raPart_validAt_iff

/-- (RA-C) for a term with an exit, in the partial mode. -/
theorem raPart_validLab_sc {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    (raPart R T).ValidLab L t M ↔ CValidLab9BA L t M :=
  show (∀ γ e, (raPart R T).ValidAt (L.at γ) (supp γ ∪ supp e) (t.den γ e) (M.at γ e)) ↔
    ∀ γ e, (scPart T).ValidAt (L.at γ) (supp γ ∪ supp e) (t.den γ e) (M.at γ e) from
  forall_congr' fun _ => forall_congr' fun _ => raPart_validAt_iff

/-- The relation of the total mode at a region is SC validity in the total mode. -/
theorem raTot_validReg_sc {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    (raTot R T).ValidReg L r P ↔ CValidRegT9BA L r P :=
  show (∀ γ, (raTot R T).ValidAt (L.at γ) (supp γ) (r.den γ) (P.sat γ)) ↔
    ∀ γ, (scTot T).ValidAt (L.at γ) (supp γ) (r.den γ) (P.sat γ) from
  forall_congr' fun _ => raTot_validAt_iff

/-- The relation of the total mode at a term with an exit is SC validity in the total mode. -/
theorem raTot_validLab_sc {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    (raTot R T).ValidLab L t M ↔ CValidLabT9BA L t M :=
  show (∀ γ e, (raTot R T).ValidAt (L.at γ) (supp γ ∪ supp e) (t.den γ e) (M.at γ e)) ↔
    ∀ γ e, (scTot T).ValidAt (L.at γ) (supp γ ∪ supp e) (t.den γ e) (M.at γ e) from
  forall_congr' fun _ => forall_congr' fun _ => raTot_validAt_iff

variable {R}

/-- ro-inv, the safety clause for RA in the partial mode, from the SC one. -/
theorem raPart_roInv {Es : EffSemD16 I} : (raPart R T).RoInv Es :=
  fun hs he hro φ => (raPart_validReg_sc R).2 (scPart_roInv R.sc_w1 ((raPart_validReg_sc R).1 hs) he hro φ)

/-- ro-inv, the safety clause for RA in the total mode, from the SC one. -/
theorem raTot_roInv {Es : EffSemD16 I} : (raTot R T).RoInv Es :=
  fun hs he hro φ => (raTot_validReg_sc R).2 (scTot_roInv R.sc_w1 ((raTot_validReg_sc R).1 hs) he hro φ)

end

end Ref

end SSA
