module

public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetySC.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ThreadTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SafetySC.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-! ## Validity -/

theorem scPart_validReg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (scPart T).ValidReg L r P ↔ CValidReg L r P := Iff.rfl

theorem scPart_validLab {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    (scPart T).ValidLab L t M ↔ CValidLab L t M := Iff.rfl

theorem scTot_validReg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (scTot T).ValidReg L r P ↔ CValidRegT L r P := Iff.rfl

theorem scTot_validLab {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    (scTot T).ValidLab L t M ↔ CValidLabT L t M := Iff.rfl

/-- forget-↓, for a region. -/
theorem _root_.SSA.Designated.SC.CValidRegT.forget {P : CAssn T Γ} {r : CTm T Γ ξ l .reg}
    (h : CValidRegT L r P) :
    CValidReg L r P := fun γ => scTot_forget (h γ)

/-- forget-↓, for a label term. -/
theorem _root_.SSA.Designated.SC.CValidLabT.forget {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CValidLabT L t M) : CValidLab L t M :=
  fun γ e => scTot_forget (s := supp γ ∪ supp e) (h γ e)

/-! ## The instances -/

section

variable {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- **SC safety in the partial mode is a safety relation.** -/
def scSafetyPart : Safety T Sg .part where
  toSafeRel := scPart T
  knMono := scPart_knMono
  ret := scPart_ret
  cons := scPart_cons
  seq := scPart_seq hE hW1
  frame := scPart_frame hW1
  forget := scPart_forget hE hW1
  loop _ := scPart_loop hE hW1
  loopT h := nomatch h
  op := scPart_op hE hW1 hI hL hSg
  observe := scPart_observe hE hW1
  fork _ := scPart_fork hW1
  forkT h := nomatch h
  join _ := scPart_join hW1
  joinT h := nomatch h
  detach := scPart_detach hW1
  newlock := scPart_newlock hW1
  acquire := scPart_acquire hW1
  release := scPart_release hW1
  destroy := scPart_destroy hW1

/-- **SC safety in the total mode is a safety relation.** -/
def scSafetyTot : Safety T Sg .tot where
  toSafeRel := scTot T
  knMono := scTot_knMono
  ret := scTot_ret
  cons := scTot_cons
  seq := scTot_seq hE hW1
  frame := scTot_frame hW1
  forget := scTot_forget_names hE hW1
  loop h := nomatch h
  loopT _ := scTot_loopT hE hW1
  op := scTot_op hE hW1 hI hL hSg
  observe := scTot_observe hE hW1
  fork h := nomatch h
  forkT _ := scTot_fork hW1
  join h := nomatch h
  joinT _ := scTot_join hW1
  detach := scTot_detach hW1
  newlock := scTot_newlock hW1 rfl
  acquire := scTot_acquire hW1 rfl
  release := scTot_release hW1 rfl
  destroy := scTot_destroy hW1

/-- **The moded safety relation of SC.** -/
def scSafety : Safety.Moded T Sg where
  rel
    | .part => scSafetyPart hE hI hW1 hL hSg
    | .tot => scSafetyTot hE hI hW1 hL hSg
  forget := scTot_forget

end

end Ref

end SSA.Designated
