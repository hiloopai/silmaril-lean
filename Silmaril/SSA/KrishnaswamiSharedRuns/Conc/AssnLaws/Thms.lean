module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiSharedRuns.Conc.MetaRules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSharedRuns.Conc.AssnLaws

/- Neel Krishnaswami, ssa-v2, lean/SSA/Generic/Calculus/Conc/AssnLaws.lean,
   revision 014e1d3abdbd796da37553646f2c993516745ff8.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-shared-runs.md. -/

public section

namespace SSA.V014e1d3a

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Interpretation 𝔸 𝒟 W} {T : Designated.Ref.ThrModel I 𝒩}
  {Sg : OpSpecs T} {𝓔 : Designated.Ref.CEffAlg T}
  {Ax : Designated.Ref.CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Designated.Ref.LTyR T.parts Γ l}

open _root_.SSA.RunOrder.Ref

variable {R : Bool → CRuleD16 → Prop}

/-- Join with the observation in either mode. The partial rule frames the observation. -/
theorem CDerOn.joinObs (hR : ∀ c, c.NoDetRo → R false c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r (((Designated.Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.join v r) (((Designated.Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  CDerOn.proof_joinObs hR μ hb h

/-- `fork`, as syntax.md 3.11 writes it: in both modes, the child ends with the lockset `∅`, and it
is typed with a pure `Φ` that the precondition `P ∗ F` entails.  In the partial mode it is the rule
`fork` of `CDer` at such a child. -/
theorem CDerOn.forkObs (hR : ∀ c, c.NoDetRo → R false c) (μ : Mode) {P Q : FmlIn T Γ}
    {F Φ : CAssn T Γ} {φ : Fx} {c : CTm T Γ ξ (.arr .unit) .reg}
    {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerOn.proof_forkObs hR μ hΦ hent hP hP' hc hr

/-- A jump to the exit: the precondition has the postcondition of the exit at the value. -/
theorem CDerOn.exit (hR : ∀ c, c.NoDetRo → R false c) (μ : Mode) {A : S.Ty}
    {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure ξ.ctx A) {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v.lg γ)) :
    CDerOn Sg 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOn.conseq (hR _ (by decide)) μ
    (CDerOn.app (hR _ (by decide)) μ (CDerOn.stoup (hR _ (by decide)) μ) v hφ)
    fun γ q hq => by rw [subst_sat]; exact h γ hq

end Rules

end Ref

end SSA.V014e1d3a
