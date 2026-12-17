module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.AssnLaws

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/AssnLaws.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Interpretation 𝔸 𝒟 W} {T : Designated.Ref.ThrModel I 𝒩}
  {𝒪 : Specified.Ref.OpSpecs T} {𝓔 : CEffAlg T}
  {Ax : Designated.Ref.CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Designated.Ref.LTyR T.parts Γ l}

set_option hygiene false in
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

theorem CDerOn.joinObs (hR : ∀ c, c.NoDetRoA1 → R false c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r (((Designated.Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (.join v r) (((Designated.Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  CDerOn.proof_joinObs hR μ hb h

theorem CDerOn.forkObs (hR : ∀ c, c.NoDetRoA1 → R false c) (μ : Mode) {P Q : FmlIn T Γ}
    {F Φ : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn 𝒪 𝓔 Ax R
      (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerOn.proof_forkObs hR μ hΦ hent hP hP' hc hr

theorem CDerOn.exit (hR : ∀ c, c.NoDetRoA1 → R false c) (μ : Mode) {A : S.Ty}
    {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure ξ.ctx A) {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v.lg γ)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOn.proof_exit hR μ v hφ h

theorem CDer.joinObs (μ : Mode) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDer 𝒪 𝓔 Ax (.reg μ L r (((Designated.Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.join v r) (((Designated.Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  (CDerOn.joinObs (fun _ _ => trivial) μ hb h.toOn).toCDer

theorem CDer.forkObs (μ : Mode) {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  (CDerOn.forkObs (fun _ _ => trivial) μ hΦ hent hP hP' hc.toOn hr.toOn).toCDer

end Rules

end Ref

end SSA.Va743ddf4
