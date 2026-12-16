module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaDerived.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaDerived

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaDerived.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-- A formula whose meaning is `emp` is the assertion `emp`. -/
theorem FmlInD16.assn_eq_emp {E : FmlInD16 T Γ} (hE : ∀ γ, T.sem (E.at γ) = {emp}) :
    E.assn = AssnD16.emp :=
  FmlInD16.proof_assn_eq_emp hE

/-- `fork` with the strongest pure assertion built in (decision 43): the child is typed at
`(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`, with `⌈P ∗ F⌉` "`P ∗ F` has a state", the least pure assertion that
`P ∗ F` entails.  A child typed with any pure `Φ` that `P ∗ F` entails is typed so, by `conseq`
(`Assn.IsPure.and_ceil_entails`). -/
theorem CDerOnD16.fork_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .fork) {P Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg}
    {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOnD16 Sg 𝓔 Ax R (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg .part L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnD16 Sg 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hc hr

/-- `fork` with the strongest pure assertion built in, in the total mode. -/
theorem CDerOnD16.forkTotal_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg}
    {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOnD16 Sg 𝓔 Ax R
      (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg .tot L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnD16 Sg 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hH hc hr

/-- `fork` at `Φ = ⊤`: the child is typed at `obs(n, ∅) ∗ P`, with no fact of the parent. -/
theorem CDerOnD16.fork_plain {R : Bool → CRuleD16 → Prop} (hf : R false .fork) (hq : R false .conseq)
    {P Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg}
    {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOnD16 Sg 𝓔 Ax R (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsAD16 T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg .part L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnD16 Sg 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf AssnD16.isPure_top (fun _ _ _ => trivial) hP (.conseq hq .part hc fun _ _ hw => hw.1) hr

/-- `fork` at `Φ = ⊤`, in the total mode. -/
theorem CDerOnD16.forkTotal_plain {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    (hq : R false .conseq)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg}
    {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOnD16 Sg 𝓔 Ax R
      (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((obsAD16 T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg .tot L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOnD16 Sg 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf AssnD16.isPure_top (fun _ _ _ => trivial) hP hH
    (.conseq hq .tot hc fun _ _ hw => hw.1) hr

/-- cong-fork with the strongest pure assertion built in (equations.md 4.12): the children are
equal at `(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`. -/
theorem CDerOnD16.congFork_ceil {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c c' : CTmD16 T Γ (.arr .unit) .reg}
    {r r' : CTmD16 T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOnD16 Sg 𝓔 Ax R (.eqReg b (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil)))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.eqReg b L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk))) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hc hr

/-- cong-fork at `Φ = ⊤`: the children are equal at `obs(n, ∅) ∗ P`. -/
theorem CDerOnD16.congFork_plain {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    (hq : R b .eqConseq)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c c' : CTmD16 T Γ (.arr .unit) .reg}
    {r r' : CTmD16 T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOnD16 Sg 𝓔 Ax R (.eqReg b (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((obsAD16 T Γ Q.lv ∅).star P.assn)))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.eqReg b L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk))) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf AssnD16.isPure_top (fun _ _ _ => trivial) hP
    (.eqConseq hq hc fun _ _ hw => hw.1) hr

/-- `fork`, as syntax.md 3.11 writes it, in both modes: the child ends with the lockset `∅` and is
typed with a pure `Φ` that the precondition entails, and in the total mode `P` has no held cell. -/
theorem CDerD16.forkBoth (μ : Mode) {P Q : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ} {φ : Fx}
    {c : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerD16 Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerD16 Sg 𝓔 Ax (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerD16 Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerD16.proof_forkBoth μ hΦ hent hP hP' hc hr

/-- **(S14), `spawn`.**

```
Γ ; P ∗ F ⊢ Φ        Φ pure
Γ | k' : (z : 1) ⇒ obs(n, ∅) ! φ ⊢ c : (obs(n, ∅) ∗ P) ∧ Φ ! ε_c        Γ | k : L ⊢ r : F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P)
Γ | k : L ⊢ spawn (k'. c); r : P ∗ F ! ⟨fork⟩ · (ε_c ∥ ⟨detach⟩ · ε)
```

`n` is the level of the formula for `emp`.  In the total mode `P` has no held cell. -/
theorem CDerD16.spawn (hlaw : CLawD16.SubstClosed 𝓔 Ax) (μ : Mode) {P E : FmlInD16 T Γ} {F Φ : CAssnD16 T Γ}
    {φ : Fx} {c : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T Γ l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hE : ∀ γ, T.sem (E.at γ) = {emp})
    (hc : CDerD16 Sg 𝓔 Ax (.reg μ (.arr .unit (obsAD16 T (.unit :: Γ) E.lv ∅) φ) c
      (((obsAD16 T Γ E.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerD16 Sg 𝓔 Ax (.reg μ L r F ε)) :
    CDerD16 Sg 𝓔 Ax (.reg μ L (.spawn P E c r) (P.assn.star F)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.detachAny ε)))) :=
  CDerD16.proof_spawn hlaw μ hΦ hent hP hP' hE hc hr

/-- `par`, from the typing of `join a; r` at the exit of the second thread.  The exit of the second
thread has the effect `1`; the rule `then` puts `⟨join(a)⟩ · ε` after it, and the rule `frame` puts
`handle(a, Q₁) ∗ F` beside it. -/
theorem CDerD16.par_of_join (hlaw : CLawD16.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlInD16 T Γ}
    {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T Γ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hj : CDerD16 Sg 𝓔 Ax (.reg μ L.wk (.join (.var .z) r.wk)
      ((handleD16 (.var .z) Q₁.wk).star (Q₂.star F).wk) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))) :
    CDerD16 Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDerD16.proof_par_of_join hlaw μ hΦ hent hP hP' h₁ h₂ hj

/-- **(S14), `par`, in the partial mode.**

```
Γ ; P₁ ∗ P₂ ∗ F ⊢ Φ        Φ pure
Γ | k₁ : (z : 1) ⇒ obs(n, ∅) ∗ Q₁ ! φ ⊢ r₁ : (obs(n, ∅) ∗ P₁) ∧ Φ ! ε₁
Γ | k₂ : (z : 1) ⇒ Q₂ ! 1 ⊢ r₂ : P₂ ! ε₂        Γ | k : L ⊢ r : Q₁ ∗ Q₂ ∗ F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P₁)
Γ | k : L ⊢ par (k₁. r₁) (k₂. r₂); r : P₁ ∗ P₂ ∗ F ! ⟨fork⟩ · (ε₁ ∥ ε₂ · ⟨join⟩ · ε)
``` -/
theorem CDerD16.par (hlaw : CLawD16.SubstClosed 𝓔 Ax) {P₁ Q₁ : FmlInD16 T Γ} {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T Γ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star F)).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star F)).sat γ).Nonempty → Precise T.sem (P₁.at γ))
    (h₁ : CDerD16 Sg 𝓔 Ax
      (.reg .part (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
        (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg .part (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDerD16 Sg 𝓔 Ax (.reg .part L r (Q₁.assn.star (Q₂.star F)) ε)) :
    CDerD16 Sg 𝓔 Ax (.reg .part L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDerD16.par_of_join hlaw .part hΦ hent hP (fun h => nomatch h) h₁ h₂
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
theorem CDerD16.parObs (hlaw : CLawD16.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlInD16 T Γ}
    {P₂ Q₂ F Φ : CAssnD16 T Γ}
    {φ : Fx} {r₁ r₂ : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).Entails Φ)
    (hP : ∀ γ, ((P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).sat γ).Nonempty →
      Precise T.sem (P₁.at γ))
    (hP' : μ = .tot → ∀ γ, ((P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F))).sat γ).Nonempty →
      ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (hb : Below Q₁.lv m O)
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg μ (.arr .unit ((obsAD16 T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      (((obsAD16 T Γ Q₁.lv ∅).star P₁.assn).and Φ) ε₁))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDerD16 Sg 𝓔 Ax (.reg μ L r (((obsAD16 T Γ m O).star Q₁.assn).star (Q₂.star F)) ε)) :
    CDerD16 Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star ((obsAD16 T Γ m O).star F)))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDerD16.proof_parObs hlaw μ hΦ hent hP hP' hb h₁ h₂ hr

end Ref

end SSA
