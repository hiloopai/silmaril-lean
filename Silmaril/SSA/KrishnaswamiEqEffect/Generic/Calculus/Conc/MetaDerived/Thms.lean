module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaDerived

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaDerived.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}

theorem CDerOn.fork_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .fork) {P Q : FmlIn T Γ}
    {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn 𝒪 𝓔 Ax R (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg .part L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn 𝒪 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf (Assn.isPure_ceil _) (Assn.entails_ceil _) hP hc hr

theorem CDerOn.forkTotal_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn 𝒪 𝓔 Ax R
      (.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg .tot L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn 𝒪 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf (Assn.isPure_ceil _) (Assn.entails_ceil _) hP hH hc hr

theorem CDerOn.fork_plain {R : Bool → CRuleD16 → Prop} (hf : R false .fork) (hq : R false .conseq)
    {P Q : FmlIn T Γ}
    {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn 𝒪 𝓔 Ax R (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg .part L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn 𝒪 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf Assn.isPure_top (fun _ _ _ => trivial) hP (.conseq hq .part hc fun _ _ hw => hw.1) hr

theorem CDerOn.forkTotal_plain {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    (hq : R false .conseq)
    {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn 𝒪 𝓔 Ax R
      (.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg .tot L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn 𝒪 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf Assn.isPure_top (fun _ _ _ => trivial) hP hH
    (.conseq hq .tot hc fun _ _ hw => hw.1) hr

theorem CDerOn.congFork_ceil {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx} {c c' : CTm T Γ ξ (.arr .unit) .reg}
    {r r' : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn 𝒪 𝓔 Ax R (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil)))
    (hr : CDerOn 𝒪 𝓔 Ax R (.eqReg b L.wk r r' ((handle (.var .z) Q.wk).star F.wk))) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf (Assn.isPure_ceil _) (Assn.entails_ceil _) hP hc hr

theorem CDerOn.congFork_plain {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    (hq : R b .eqConseq)
    {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx} {c c' : CTm T Γ ξ (.arr .unit) .reg}
    {r r' : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn 𝒪 𝓔 Ax R (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn)))
    (hr : CDerOn 𝒪 𝓔 Ax R (.eqReg b L.wk r r' ((handle (.var .z) Q.wk).star F.wk))) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf Assn.isPure_top (fun _ _ _ => trivial) hP
    (.eqConseq hq hc fun _ _ hw => hw.1) hr

theorem CDer.forkBoth (μ : Mode) {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDer.proof_forkBoth μ hΦ hent hP hP' hc hr

theorem CDer.spawn (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P E : FmlIn T Γ} {F Φ : CAssn T Γ}
    {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T Γ ξ l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hE : ∀ γ, T.sem (E.at γ) = {emp})
    (hc : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit (Designated.Ref.obsA T (.unit :: Γ) E.lv ∅) φ) c
      (((Designated.Ref.obsA T Γ E.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L r F ε)) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.spawn P E c r) (P.assn.star F)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.detachAny ε)))) :=
  CDer.proof_spawn hlaw μ hΦ hent hP hP' hE hc hr

theorem CDer.par_of_join (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ}
    {P₂ Q₂ F Φ : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T Γ ξ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (h₁ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((Designated.Ref.obsA T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hj : CDer 𝒪 𝓔 Ax (.reg μ L.wk (.join (.var .z) r.wk)
      ((handle (.var .z) Q₁.wk).star (Q₂.star F).wk) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDer.proof_par_of_join hlaw μ hΦ hent hP hP' h₁ h₂ hj

theorem CDer.par (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {P₁ Q₁ : FmlIn T Γ} {P₂ Q₂ F Φ : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T Γ ξ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (h₁ : CDer 𝒪 𝓔 Ax
      (.reg .part (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
        (((Designated.Ref.obsA T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg .part (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDer 𝒪 𝓔 Ax (.reg .part L r (Q₁.assn.star (Q₂.star F)) ε)) :
    CDer 𝒪 𝓔 Ax (.reg .part L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDer.par_of_join hlaw .part hΦ hent hP (fun h => nomatch h) h₁ h₂
    (.join (Q := Q₁.wk) (hr.wk_reg hlaw (.base T.tid)))

theorem CDer.parObs (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ}
    {P₂ Q₂ F Φ : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F))).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F))).sat γ).Nonempty →
      Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F))).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (hb : Below Q₁.lv m O)
    (h₁ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((Designated.Ref.obsA T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L r (((Designated.Ref.obsA T Γ m O).star Q₁.assn).star (Q₂.star F)) ε)) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star ((Designated.Ref.obsA T Γ m O).star F)))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDer.proof_parObs hlaw μ hΦ hent hP hP' hb h₁ h₂ hr

end Ref

end SSA.Va743ddf4
