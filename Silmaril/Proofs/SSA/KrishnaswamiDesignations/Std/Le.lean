module

public import Silmaril.SSA.KrishnaswamiValidity.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Le.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_flipEmp : (specs 𝔸).FlipEmp (thr 𝔸) := fun {Γ} ξ P => by
  refine ⟨.unit, entails_of_eq ?_, entails_of_eq ?_⟩
  · have e : ((specs 𝔸).sp (model 𝔸).flip.op).preAt ((model 𝔸).flip.unit (Γ := ξ.ctx)).lg .unit =
        (Assn.emp : Assn (model 𝔸).toInterpretation Γ) := rfl
    rw [e, Ref.liftA_emp, Ref.emp_star]
  · have e : ((specs 𝔸).sp (model 𝔸).flip.op).postAt ((model 𝔸).flip.unit (Γ := ξ.ctx)).lg
        .unit = (Assn.emp : Assn (model 𝔸).toInterpretation _) := rfl
    rw [e, Ref.liftA_emp, Ref.emp_star]

variable {𝓔 : CEffAlg (thr 𝔸)} {R : Bool → CRuleD16 → Prop} {b : Bool}

theorem proof_choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    ChoiceRules (specs 𝔸) 𝓔 (ax 𝔸) R b where
  conseq := conseq
  op := op
  case := case
  fresh := fresh
  lawSubst _ _ := CLaw.substClosed ax_substClosed
  refl := refl
  symm := symm
  trans := trans
  eqConseq := eqConseq
  congOp := congOp
  congCase := congCase
  sumEta := sumEta
  law := law
  spec := proof_flipEmp
  discard _ r _ := ax.flipDiscard r
  swap _ r r' _ := ax.flipSwap r r'
  assoc _ r₁ r₂ r₃ _ := ax.flipAssoc r₁ r₂ r₃

end SC.Std

end SSA.Designated
