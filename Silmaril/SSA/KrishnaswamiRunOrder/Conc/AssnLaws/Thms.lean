module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.AssnLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/AssnLaws.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Interpretation 𝔸 𝒟 W} {T : Designated.Ref.ThrModel I 𝒩} {Sg : Specified.Ref.OpSpecs T} {𝓔 : Designated.Ref.CEffAlg T}
  {Ax : Designated.Ref.CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Designated.Ref.LTyR T.parts Γ l}

open _root_.SSA.RunOrder.Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

/-- `join`, as syntax.md 3.11 writes it: in both modes, with the `obs`.  In the partial mode it is
the rule `join` of `CDer` with the `obs` in the frame.  For a set of rules that has every rule but
`eq-effect`, `det` and `fix-unif`. -/
theorem CDerOn.joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlIn T Γ}
    {F : CAssn T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r (((Designated.Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.join v r) (((Designated.Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  CDerOn.proof_joinObs hR μ hb h

/-- `fork`, as syntax.md 3.11 writes it: in both modes, the child ends with the lockset `∅`, and it
is typed with a pure `Φ` that the precondition `P ∗ F` entails.  In the partial mode it is the rule
`fork` of `CDer` at such a child. -/
theorem CDerOn.forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlIn T Γ}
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
theorem CDerOn.exit (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {A : S.Ty}
    {Q : CAssn T (A :: Γ)} {φ : Fx} (v : Tm S .pure ξ.ctx A) {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v.lg γ)) :
    CDerOn Sg 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOn.conseq ok μ (CDerOn.app ok μ (CDerOn.stoup ok μ) v hφ) fun γ q hq => by
    rw [subst_sat]
    exact h γ hq

/-- `join`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer.joinObs (μ : Mode) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDer Sg 𝓔 Ax (.reg μ L r (((Designated.Ref.obsA T Γ m O).star Q.assn).star F) ε)) :
    CDer Sg 𝓔 Ax (.reg μ L (.join v r) (((Designated.Ref.obsA T Γ m O).star (handle v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  (CDerOn.joinObs (fun _ _ => trivial) μ hb h.toOn).toCDer

/-- `fork`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer.forkObs (μ : Mode) {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer Sg 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  (CDerOn.forkObs (fun _ _ => trivial) μ hΦ hent hP hP' hc.toOn hr.toOn).toCDer

end Rules

end Ref

end SSA.RunOrder
