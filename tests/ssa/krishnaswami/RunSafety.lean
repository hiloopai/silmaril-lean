module

import Silmaril.SSA.KrishnaswamiRunSafety.Conc.SoundRuns.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst.Thms

/-! Apply Neel Krishnaswami's two soundness theorems to one derivation and test a closed atomic program. -/

namespace SSA.Guarded.Ref

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Sg : Specs I.toInterpretation}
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

end SSA.Guarded.Ref

namespace SSA.RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

example (m : Mem 𝔸) (V : RA.View 𝔸) :
    let M := machW 𝔸 (Counting.IFam 𝔸)
    let u := (St.init (Tree.forget (obsLock (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V)
    ¬ RPoolFaults M u m ∧ ∀ N x V' m', RPoolExitsV M u m N x V' m' → x = Val.num 0 ∨ x = Val.num 1 :=
  ⟨obsLock_not_faults m V, fun _ _ _ _ hx => obsLock_exits_bit hx⟩

end SSA.RAV.Atomic
