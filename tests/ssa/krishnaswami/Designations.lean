module

import Silmaril.SSA.KrishnaswamiDesignations.Compatibility.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Sig.Conserv.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Sig.LTmMap.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Conc.SoundRuns.Thms

/-! Public use of Neel Krishnaswami's indexed calculus and Silmaril's record conversions. -/

namespace SSA

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

example (M : Guarded.Ref.Model 𝔸 S W) :
    let p := Guarded.Ref.Model.indexEquiv M
    p.2.mach = M.mach ∧ p.2.Observable = M.Observable ∧
      Guarded.Ref.Model.indexEquiv.symm p = M := ⟨rfl, rfl, rfl⟩

example (I : Guarded.Ref.Interpretation 𝔸 S W) (T : Guarded.Ref.ThrModel I) :
    let p := Guarded.Ref.ThrModel.indexEquiv I T
    (Sig.Des.splitEquiv S T.des).2 = p.1 ∧ p.2.sem = T.sem ∧
      (Guarded.Ref.ThrModel.indexEquiv I).symm p = T := ⟨rfl, rfl, rfl⟩

namespace Designated

/-- Both maps agree even when the signature morphism identifies base types. -/
example (h : Sig.Hom S S') (N : S.ThrDes) {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (u : LTm S Γ L P) : (u.map h).toDesignated (h.thr N) = (u.toDesignated N).map h :=
  LTm.toE_map h N u

/-- Without extra axioms the inclusion reflects as well as preserves equality. -/
example (N : S.ThrDes) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u v : LTm S Γ L P) :
    EEqv (fun {_ _} (_ _ : ETm N _ _ .reg) => False)
      (u.toDesignated N) (v.toDesignated N) ↔ LEqv u v :=
  LEqv.toE_iff

end Designated
end SSA

namespace SSA.Designated.Ref

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {D : S.BaseDes} {N : S.ThrDes}
  {I : Model 𝔸 D W} {T : ThrModel I.toInterpretation N} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Es : SC.EffSem I}

example (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : SC.EffGens Es Sg 𝓔) {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (ho : ∀ b, ¬ R b .roInv) (hr : ¬ R false .eqEffectReg) (hl : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε)) :
    CJudg.Valid Es (.reg .part L r P ε : CJudg T 𝓔) ∧ (scRuns T).ValidReg L r P :=
  ⟨CDerOn.valid hE hI hW hL hS hG hr hl h,
    CDerOn.reg_validRuns hE hI hW hL hS hG ho hr hl h⟩

end SSA.Designated.Ref
