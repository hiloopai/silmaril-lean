module

import Silmaril.SSA.CASStage.Thms

/-! Result-returning programs in Neel Krishnaswami's atomic stage.
Each has both a derivation and a separate validity proof at the RA relation. -/

namespace SSA.CASStage

open Nom RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (ThrModel OpSpec CAssn CEffAlg CAx CTm LTyR)
open Lockset.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {N : sig.ThrDes} {T : ThrModel (interp A Fam) N} {Γ : Ctx sig} {ξ : Comp Γ}
    {app : Fam → Val A → T.Fml}
    {ha : ∀ (π : FinPerm A) (Q : Fam) (y : Val A), app (π • Q) (π • y) = π • app Q y}
    {E : CEffAlg T} {Ax : CAx T} {R : Bool → SSA.Ref.CRuleD16 → Prop} {ε : E.E Γ}

-- Compare with w and write w on equality. The frame is unchanged and
-- readback learns about the observed value. The effect still includes CAS.
example (st : R false .stoup) (br : R false .app) (op : R false .op)
    (a : (casSpec T app ha).AnnIn Γ) (l : Tm sig .pure ξ.ctx (.base .loc))
    (w : Tm sig .pure ξ.ctx (.base .val)) (F : CAssn T Γ) :
    let v : Tm sig .pure ξ.ctx (src .cas) := .pair l (.pair w w)
    let L : LTyR T.parts Γ (.arr (trg .cas)) :=
      .arr _ (readback a v.lg .unit F F) (E.fx (E.wk (A := trg .cas) ε))
    let r : CTm T Γ ξ (.arr (trg .cas)) .reg := .op (.inr .cas) v (.app .stoup (.var .z))
    let P := (OpSpec.preAt a v.lg .unit).star F
    CDerOn (aSpecs T app ha) E Ax R (.reg .part L r P (E.seq (E.act (.inr .cas) v.lg) ε)) ∧
      (aPart T app).ValidReg L r P := by
  intro v L r P
  have h : Transfer a v.lg .unit F F := cas_preserve a v.lg .unit F (by
    intro γ
    simp only [v, Tm.lg, Tm.ren]
    rw [Designated.Ref.Interpretation.val.eq_5, Designated.Ref.Interpretation.val.eq_5])
  exact return_op st br op .cas a v .unit (fun _ => trivial)
    ((exchange_iff ..).2 ((learn_iff ..).2 h))

-- Supply the initial resource beside F. Return the whole token, F and
-- the fresh-name fact. Only allocation needs precision of the family.
example (st : R false .stoup) (br : R false .app) (fresh : R false .opFresh)
    (a : (allocAtSpec T app ha).AnnIn Γ) (v : Tm sig .pure ξ.ctx (src .allocAt))
    (precise : ∀ γ u, Precise T.sem (app (a.at γ) u)) (F : CAssn T Γ) :
    let L : LTyR T.parts Γ (.arr (trg .allocAt)) :=
      .arr _ (((OpSpec.postAt a v.lg .unit).star F.wk).and .fresh)
        (E.fx (E.wk (A := trg .allocAt) ε))
    let r : CTm T Γ ξ (.arr (trg .allocAt)) .reg :=
      .op (.inr .allocAt) v (.app .stoup (.var .z))
    let P := (OpSpec.preAt a v.lg .unit).star ((allocReserve a v.lg).star F)
    CDerOn (aSpecs T app ha) E Ax R (.reg .part L r P (E.seq (E.act (.inr .allocAt) v.lg) ε)) ∧
      (aPart T app).ValidReg L r P :=
  return_alloc st br fresh a v .unit precise (alloc_reserved a v.lg .unit F)

-- Exchange deposits the new resource and withdraws the old one. Unshare
-- needs no deposit and converts the whole atomic cell to heap ownership.
example (st : R false .stoup) (br : R false .app) (op : R false .op)
    (a : (xchgSpec T app ha).AnnIn Γ) (v : Tm sig .pure ξ.ctx (src .xchg)) (F : CAssn T Γ) :
    let B := (OpSpec.postAt a v.lg .unit).star ((OpSpec.takeAt a v.lg .unit).star F.wk)
    let L : LTyR T.parts Γ (.arr (trg .xchg)) := .arr _ B (E.fx (E.wk (A := trg .xchg) ε))
    let r : CTm T Γ ξ (.arr (trg .xchg)) .reg := .op (.inr .xchg) v (.app .stoup (.var .z))
    let P := (OpSpec.preAt a v.lg .unit).star ((xchgReserve a v.lg).star F)
    CDerOn (aSpecs T app ha) E Ax R (.reg .part L r P (E.seq (E.act (.inr .xchg) v.lg) ε)) ∧
      (aPart T app).ValidReg L r P :=
  return_op st br op .xchg a v .unit (fun _ => trivial) (xchg_reserved a v.lg .unit F)

example (st : R false .stoup) (br : R false .app) (op : R false .op)
    (a : (unshareSpec T app ha).AnnIn Γ) (v : Tm sig .pure ξ.ctx (src .unshare)) (F : CAssn T Γ) :
    let B := (OpSpec.postAt a v.lg .unit).star ((OpSpec.takeAt a v.lg .unit).star F.wk)
    let L : LTyR T.parts Γ (.arr (trg .unshare)) := .arr _ B (E.fx (E.wk (A := trg .unshare) ε))
    let r : CTm T Γ ξ (.arr (trg .unshare)) .reg := .op (.inr .unshare) v (.app .stoup (.var .z))
    let P := (OpSpec.preAt a v.lg .unit).star F
    CDerOn (aSpecs T app ha) E Ax R (.reg .part L r P (E.seq (E.act (.inr .unshare) v.lg) ε)) ∧
      (aPart T app).ValidReg L r P :=
  return_op st br op .unshare a v .unit (fun _ => trivial) (unshare_recover a v.lg .unit F)

end SSA.CASStage
