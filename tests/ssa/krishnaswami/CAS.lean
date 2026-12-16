module

import Silmaril.SSA.KrishnaswamiCAS.Thms

/-! Silmaril clients of Neel Krishnaswami's SSA calculus at bed92cca. -/

open SSA Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type}
  [NomSepAlg 𝔸 W] {I : Marked.Ref.Model 𝔸 S W} {T : Marked.Ref.ThrModel I}
  {Γ : Ctx S} {l : S.LTy}

-- Beta reduction preserves the denotation even when the body contains thread operations.
example {A : S.Ty} (v : Tm S .pure Γ A) (r : ETm S T.tid T.lck (A :: Γ) l .reg) :
    (ETm.app (.lam r) v).den T = (r.subst₁ v).den T :=
  EEqv.den_eq_noAx (.arr_beta r v)

-- Erased equations with no additional axioms preserve the tree after filling any region context.
example {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {ξ : Comp Γ}
    (C : Marked.Ref.CCtx T Γ' ξ' l' Γ ξ l .reg) {r r' : Marked.Ref.CTm T Γ' ξ' l' .reg}
    (h : EEqv (fun _ _ => False) r.er r'.er) :
    (C.plug r).er.den T = (C.plug r').er.den T :=
  Marked.Ref.CCtx.er_plug_den_eq Ref.AxLab.none C h

-- Partial validity agrees across two RA machines over the same SC machine.
example {U V : Type} [NomSepAlg 𝔸 U] [NomSepAlg 𝔸 V]
    (R : RAV.Over I.Mt U) (R' : RAV.Over I.Mt V) {ξ : Comp Γ}
    {L : Marked.Ref.LTyR T.parts Γ l} {P : Marked.Ref.CAssn T Γ}
    {r : Marked.Ref.CTm T Γ ξ l .reg} :
    (Ref.raPart R T).ValidReg L r P ↔ (Ref.raPart R' T).ValidReg L r P :=
  (Ref.raPart_validReg_sc R).trans (Ref.raPart_validReg_sc R').symm

-- Two proofs of the same inference, including the same enabled-rule premises.
example : @Marked.Ref.CDerOn.sound_ra_direct = @Marked.Ref.CDerOn.sound_ra := rfl
example : @RAV.sound_ra_std_direct = @Marked.RAV.sound_ra_std := rfl

-- The revised domain-first binder order computes to the same map.
example {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x) :
    @Marked.Nom.Res.map 𝔸 _ _ X _ Y _ f hf = @Nom.Res.map 𝔸 _ _ X Y _ _ f hf := rfl

example {A B : Type} : (ContMonad.codiag : (B ⊕ A) ⊕ A → B ⊕ A) = Sum.elim id Sum.inr := rfl

#check Marked.Ref.ThrModel.interp
#check ETm.den_eq_interpL
#check Ref.CtxEqAt.of_er_eeqv
#check RAV.Atomic.ATriple.cas
