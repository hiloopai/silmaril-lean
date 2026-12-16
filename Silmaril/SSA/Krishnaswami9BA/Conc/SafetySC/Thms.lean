module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.StepTot.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ThreadTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/SafetySC.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# SC safety is a safety relation, in each mode (notes/concurrent/safety.md 4.1, 4.2)

* `scPart_validReg`, `scPart_validLab`, `scTot_validReg`, `scTot_validLab`: validity in the
  relation of SC of a mode is the validity of `Conc/Valid.lean` and `Conc/ValidTot.lean`, by
  definition.
* `scSafetyPart`, `scSafetyTot`: the relation of SC in the partial mode and in the total mode,
  with the laws and the clauses, for a model that is equivariant and has (W1), whose actions invent
  no name and are local, and specifications that are valid.
* `scSafety`: **the moded safety relation of SC**.
-/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-! ## Validity -/

theorem scPart_validReg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    (scPart T).ValidReg L r P ↔ CValidReg9BA L r P := Iff.rfl

theorem scPart_validLab {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    (scPart T).ValidLab L t M ↔ CValidLab9BA L t M := Iff.rfl

theorem scTot_validReg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    (scTot T).ValidReg L r P ↔ CValidRegT9BA L r P := Iff.rfl

theorem scTot_validLab {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    (scTot T).ValidLab L t M ↔ CValidLabT9BA L t M := Iff.rfl

/-- forget-↓, for a region. -/
theorem CValidRegT9BA.forget {P : CAssnD16 T Γ} {r : CTm9BA T Γ ξ l .reg} (h : CValidRegT9BA L r P) :
    CValidReg9BA L r P := fun γ => scTot_forget (h γ)

/-- forget-↓, for a label term. -/
theorem CValidLabT9BA.forget {M : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)}
    (h : CValidLabT9BA L t M) : CValidLab9BA L t M :=
  fun γ e => scTot_forget (s := supp γ ∪ supp e) (h γ e)

/-! ## The instances -/

section

variable {Sg : SpecsD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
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

end SSA
