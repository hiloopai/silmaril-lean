module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaDerived.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaDerived

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaDerived.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-- `fork`, as syntax.md 3.11 writes it, in both modes: the child ends with the lockset `∅` and is
typed with a pure `Φ` that the precondition entails, and in the total mode `P` has no held cell. -/
theorem Graded.CDer.forkBoth (μ : Mode) {P Q : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ} {φ : Fx}
    {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : Graded.CDer Sg 𝓔 Ax (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  Graded.CDer.proof_forkBoth μ hΦ hent hP hP' hc hr

/-- **(S14), `spawn`.**

```
Γ ; P ∗ F ⊢ Φ        Φ pure
Γ | k' : (z : 1) ⇒ obs(n, ∅) ! φ ⊢ c : (obs(n, ∅) ∗ P) ∧ Φ ! ε_c        Γ | k : L ⊢ r : F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P)
Γ | k : L ⊢ spawn (k'. c); r : P ∗ F ! ⟨fork⟩ · (ε_c ∥ ⟨detach⟩ · ε)
```

`n` is the level of the formula for `emp`.  In the total mode `P` has no held cell. -/
theorem Graded.CDer.spawn (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P E : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ}
    {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T Γ ξ l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hE : ∀ γ, T.sem (E.at γ) = {emp})
    (hc : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit (obsAD16 T (.unit :: Γ) E.lv ∅) φ) c
      (((obsAD16 T Γ E.lv ∅).star P.assn).and Φ) εc))
    (hr : Graded.CDer Sg 𝓔 Ax (.reg μ L r F ε)) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.spawn P E c r) (P.assn.star F)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.detachAny ε)))) :=
  Graded.CDer.proof_spawn hlaw μ hΦ hent hP hP' hE hc hr

/-- `par`, from the typing of `join a; r` at the exit of the second thread.  The exit of the second
thread has the effect `1`; the rule `then` puts `⟨join(a)⟩ · ε` after it, and the rule `frame` puts
`handle(a, Q₁) ∗ F` beside it. -/
theorem Graded.CDer.par_of_join (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlInD16 T Γ}
    {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T Γ ξ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hj : Graded.CDer Sg 𝓔 Ax (.reg μ L.wk (.join (.var .z) r.wk)
      ((handleD16 (.var .z) Q₁.wk).star (Q₂.star F).wk) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  Graded.CDer.proof_par_of_join hlaw μ hΦ hent hP hP' h₁ h₂ hj

/-- **(S14), `par`, in the partial mode.**

```
Γ ; P₁ ∗ P₂ ∗ F ⊢ Φ        Φ pure
Γ | k₁ : (z : 1) ⇒ obs(n, ∅) ∗ Q₁ ! φ ⊢ r₁ : (obs(n, ∅) ∗ P₁) ∧ Φ ! ε₁
Γ | k₂ : (z : 1) ⇒ Q₂ ! 1 ⊢ r₂ : P₂ ! ε₂        Γ | k : L ⊢ r : Q₁ ∗ Q₂ ∗ F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P₁)
Γ | k : L ⊢ par (k₁. r₁) (k₂. r₂); r : P₁ ∗ P₂ ∗ F ! ⟨fork⟩ · (ε₁ ∥ ε₂ · ⟨join⟩ · ε)
``` -/
theorem Graded.CDer.par (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) {P₁ Q₁ : FmlInD16 T Γ} {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T Γ ξ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (h₁ : Graded.CDer Sg 𝓔 Ax
      (.reg .part (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
        (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg .part (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : Graded.CDer Sg 𝓔 Ax (.reg .part L r (Q₁.assn.star (Q₂.star F)) ε)) :
    Graded.CDer Sg 𝓔 Ax (.reg .part L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  Graded.CDer.par_of_join hlaw .part hΦ hent hP (fun h => nomatch h) h₁ h₂
    (.join (Q := Q₁.wk) (hr.wk_reg hlaw (.base T.tid)))

/-- **(S14), `par`, in both modes**, with an `obs(m, O)` in the frame and the level of `Q₁` below
`(m, O)`.

```
Γ ; P₁ ∗ P₂ ∗ obs(m, O) ∗ F ⊢ Φ        Φ pure                      n = lvl(Q₁) below (m, O)
Γ | k₁ : (z : 1) ⇒ obs(n, ∅) ∗ Q₁ ! φ ⊢ r₁ : (obs(n, ∅) ∗ P₁) ∧ Φ ! ε₁
Γ | k₂ : (z : 1) ⇒ Q₂ ! 1 ⊢ r₂ : P₂ ! ε₂        Γ | k : L ⊢ r : obs(m, O) ∗ Q₁ ∗ Q₂ ∗ F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P₁)
Γ | k : L ⊢ par (k₁. r₁) (k₂. r₂); r : P₁ ∗ P₂ ∗ obs(m, O) ∗ F ! ⟨fork⟩ · (ε₁ ∥ ε₂ · ⟨join⟩ · ε)
```

In the total mode `P₁` has no held cell. -/
theorem Graded.CDer.parObs (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlInD16 T Γ}
    {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).sat γ).Nonempty →
      Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (hb : Below Q₁.lv m O)
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : Graded.CDer Sg 𝓔 Ax (.reg μ L r (((obsAD16 T Γ m O).star Q₁.assn).star (Q₂.star F)) ε)) :
    Graded.CDer Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F)))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  Graded.CDer.proof_parObs hlaw μ hΦ hent hP hP' hb h₁ h₂ hr

end Ref

end SSA
