module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.Assn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Sg : Ref.SpecsD16 I} {𝓔 : Ref.CEffAlg9BA T}
  {Ax : Ref.CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Ref.LTyRD16 T.parts Γ l}

open Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

/-- `join`, as syntax.md 3.11 writes it: in both modes, with the `obs`.  In the partial mode it is
the rule `join` of `CDer` with the `obs` in the frame.  For a set of rules that has every rule but
`eq-effect`, `det` and `fix-unif`. -/
theorem CDerOn9BA.joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r (((Ref.obsAD16 T Γ m O).star Q.assn).star F) ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsAD16 T Γ m O).star (handleD16 v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  CDerOn9BA.proof_joinObs hR μ hb h

/-- `fork`, as syntax.md 3.11 writes it: in both modes, the child ends with the lockset `∅`, and it
is typed with a pure `Φ` that the precondition `P ∗ F` entails.  In the partial mode it is the rule
`fork` of `CDer` at such a child. -/
theorem CDerOn9BA.forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlInD16 T Γ}
    {F Φ : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn9BA Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Ref.obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerOn9BA.proof_forkObs hR μ hΦ hent hP hP' hc hr

/-- A jump to the exit: the precondition has the postcondition of the exit at the value. -/
theorem CDerOn9BA.exit (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {A : S.Ty}
    {Q : CAssnD16 T (A :: Γ)} {φ : Fx} (v : Tm S .pure ξ.ctx A) {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hφ : φ.le (𝓔.fx ε)) (h : ∀ γ, P.sat γ ⊆ Q.sat (γ, I.val v.lg γ)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ (.arr A Q φ) (.app .stoup v) P ε) :=
  CDerOn9BA.conseq ok μ (CDerOn9BA.app ok μ (CDerOn9BA.stoup ok μ) v hφ) fun γ q hq => by
    rw [subst_satD16]
    exact h γ hq

/-- `join`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer9BA.joinObs (μ : Mode) {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDer9BA Sg 𝓔 Ax (.reg μ L r (((Ref.obsAD16 T Γ m O).star Q.assn).star F) ε)) :
    CDer9BA Sg 𝓔 Ax (.reg μ L (.join v r) (((Ref.obsAD16 T Γ m O).star (handleD16 v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) :=
  (CDerOn9BA.joinObs (fun _ _ => trivial) μ hb h.toOn).toCDer

/-- `fork`, as syntax.md 3.11 writes it, for all the rules. -/
theorem CDer9BA.forkObs (μ : Mode) {P Q : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ} {φ : Fx}
    {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer9BA Sg 𝓔 Ax (.reg μ (.arr .unit ((Ref.obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Ref.obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer9BA Sg 𝓔 Ax (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer9BA Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  (CDerOn9BA.forkObs (fun _ _ => trivial) μ hΦ hent hP hP' hc.toOn hr.toOn).toCDer

end Rules

end Std

end SSA
