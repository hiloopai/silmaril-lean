module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Le.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Le.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_flipEmp : (specsD16 𝔸).FlipEmp (thrD16 𝔸) := fun {Γ} ξ P => by
  refine ⟨.unit, entails_of_eqD16 ?_, entails_of_eqD16 ?_⟩
  · have e : ((specsD16 𝔸).sp (modelD16 𝔸).flip.op).preAt ((modelD16 𝔸).flip.unit (Γ := ξ.ctx)).lg .unit =
        (AssnD16.emp : AssnD16 (modelD16 𝔸) Γ) := rfl
    rw [e, liftA_empD16, emp_starD16]
  · have e : ((specsD16 𝔸).sp (modelD16 𝔸).flip.op).postAt ((modelD16 𝔸).flip.unit (Γ := ξ.ctx)).lg
        .unit = (AssnD16.emp : AssnD16 (modelD16 𝔸) _) := rfl
    rw [e, liftA_empD16, emp_starD16]

variable {𝓔 : CEffAlg9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop} {b : Bool}

theorem proof_choiceRules (conseq : R false .conseq) (op : R false .op) (case : R false .case)
    (fresh : ∀ b, R b .congOpFresh → R b .eqConseq) (refl : R b .reflReg) (symm : R b .symmReg)
    (trans : R b .transReg) (eqConseq : R b .eqConseq) (congOp : R b .congOp)
    (congCase : R b .congCase) (sumEta : R b .sumEta) (law : R b .law) :
    ChoiceRules (specsD16 𝔸) 𝓔 (ax9BA 𝔸) R b where
  conseq := conseq
  op := op
  case := case
  fresh := fresh
  lawSubst _ _ := CLaw9BA.substClosed ax_substClosed9BA
  refl := refl
  symm := symm
  trans := trans
  eqConseq := eqConseq
  congOp := congOp
  congCase := congCase
  sumEta := sumEta
  law := law
  spec := proof_flipEmp
  discard _ r _ := ax9BA.flipDiscard r
  swap _ r r' _ := ax9BA.flipSwap r r'
  assoc _ r₁ r₂ r₃ _ := ax9BA.flipAssoc r₁ r₂ r₃

end Std

end SSA
