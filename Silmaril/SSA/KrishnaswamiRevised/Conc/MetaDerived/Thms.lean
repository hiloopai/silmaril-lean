module

public import Silmaril.SSA.Krishnaswami.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Assn.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaDerived

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaDerived.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR T.parts Γ l}

/-- `fork`, as syntax.md 3.11 writes it, in both modes: the child ends with the lockset `∅`, and in
the total mode `P` has no held cell. -/
theorem CDerRev.forkBoth (μ : Mode) {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerRev Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerRev Sg 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerRev Sg 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  CDerRev.proof_forkBoth μ hP hP' hc hr

/-- **(S14), `spawn`.**

```
Γ | k' : (z : 1) ⇒ obs(n, ∅) ! φ ⊢ c : obs(n, ∅) ∗ P ! ε_c        Γ | k : L ⊢ r : F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P)
Γ | k : L ⊢ spawn (k'. c); r : P ∗ F ! ⟨fork⟩ · (ε_c ∥ ⟨detach⟩ · ε)
```

`n` is the level of the formula for `emp`.  In the total mode `P` has no held cell. -/
theorem CDerRev.spawn (hlaw : CLawRev.SubstClosed 𝓔 Ax) (μ : Mode) {P E : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hE : ∀ γ, T.sem (E.at γ) = {emp})
    (hc : CDerRev Sg 𝓔 Ax (.reg μ (.arr .unit (obsA T (.unit :: Γ) E.lv ∅) φ) c
      ((obsA T Γ E.lv ∅).star P.assn) εc))
    (hr : CDerRev Sg 𝓔 Ax (.reg μ L r F ε)) :
    CDerRev Sg 𝓔 Ax (.reg μ L (.spawn P E c r) (P.assn.star F)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.detachAny ε)))) :=
  CDerRev.proof_spawn hlaw μ hP hP' hE hc hr

/-- `par`, from the typing of `join a; r` at the exit of the second thread.  The exit of the second
thread has the effect `1`; the rule `then` puts `⟨join(a)⟩ · ε` after it, and the rule `frame` puts
`handle(a, Q₁) ∗ F` beside it. -/
theorem CDerRev.par_of_join (hlaw : CLawRev.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ} {P₂ Q₂ F : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P₁.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (h₁ : CDerRev Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      ((obsA T Γ Q₁.lv ∅).star P₁.assn) ε₁))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hj : CDerRev Sg 𝓔 Ax (.reg μ L.wk (.join (.var .z) r.wk)
      ((handle (.var .z) Q₁.wk).star (Q₂.star F).wk) (𝓔.seq (𝓔.joinT (.var .z)) (𝓔.wk ε)))) :
    CDerRev Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDerRev.proof_par_of_join hlaw μ hP hP' h₁ h₂ hj

/-- **(S14), `par`, in the partial mode.**

```
Γ | k₁ : (z : 1) ⇒ obs(n, ∅) ∗ Q₁ ! φ ⊢ r₁ : obs(n, ∅) ∗ P₁ ! ε₁
Γ | k₂ : (z : 1) ⇒ Q₂ ! 1 ⊢ r₂ : P₂ ! ε₂        Γ | k : L ⊢ r : Q₁ ∗ Q₂ ∗ F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P₁)
Γ | k : L ⊢ par (k₁. r₁) (k₂. r₂); r : P₁ ∗ P₂ ∗ F ! ⟨fork⟩ · (ε₁ ∥ ε₂ · ⟨join⟩ · ε)
``` -/
theorem CDerRev.par (hlaw : CLawRev.SubstClosed 𝓔 Ax) {P₁ Q₁ : FmlIn T Γ} {P₂ Q₂ F : CAssn T Γ} {φ : Fx}
    {r₁ r₂ : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P₁.at γ))
    (h₁ : CDerRev Sg 𝓔 Ax (.reg .part (.arr .unit ((obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      ((obsA T Γ Q₁.lv ∅).star P₁.assn) ε₁))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg .part (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDerRev Sg 𝓔 Ax (.reg .part L r (Q₁.assn.star (Q₂.star F)) ε)) :
    CDerRev Sg 𝓔 Ax (.reg .part L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star F))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDerRev.par_of_join hlaw .part hP (fun h => nomatch h) h₁ h₂
    (.join (Q := Q₁.wk) (hr.wk_reg hlaw (.base T.tid)))

/-- **(S14), `par`, in both modes**, with an `obs(m, O)` in the frame and the level of `Q₁` below
`(m, O)`.

```
Γ | k₁ : (z : 1) ⇒ obs(n, ∅) ∗ Q₁ ! φ ⊢ r₁ : obs(n, ∅) ∗ P₁ ! ε₁        n = lvl(Q₁) below (m, O)
Γ | k₂ : (z : 1) ⇒ Q₂ ! 1 ⊢ r₂ : P₂ ! ε₂        Γ | k : L ⊢ r : obs(m, O) ∗ Q₁ ∗ Q₂ ∗ F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P₁)
Γ | k : L ⊢ par (k₁. r₁) (k₂. r₂); r : P₁ ∗ P₂ ∗ obs(m, O) ∗ F ! ⟨fork⟩ · (ε₁ ∥ ε₂ · ⟨join⟩ · ε)
```

In the total mode `P₁` has no held cell. -/
theorem CDerRev.parObs (hlaw : CLawRev.SubstClosed 𝓔 Ax) (μ : Mode) {P₁ Q₁ : FmlIn T Γ} {P₂ Q₂ F : CAssn T Γ}
    {φ : Fx} {r₁ r₂ : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε₁ ε₂ ε : 𝓔.E Γ}
    (hP : ∀ γ, Precise T.sem (P₁.at γ)) (hP' : μ = .tot → ∀ γ, ∀ p ∈ T.sem (P₁.at γ), NoHeld p)
    (hb : Below Q₁.lv m O)
    (h₁ : CDerRev Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) Q₁.lv ∅).star Q₁.wk.assn) φ) r₁
      ((obsA T Γ Q₁.lv ∅).star P₁.assn) ε₁))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg μ (.arr .unit Q₂.wk Fx.one) r₂ P₂ ε₂))
    (hr : CDerRev Sg 𝓔 Ax (.reg μ L r (((obsA T Γ m O).star Q₁.assn).star (Q₂.star F)) ε)) :
    CDerRev Sg 𝓔 Ax (.reg μ L (.par P₁ Q₁ r₁ r₂ r) (P₁.assn.star (P₂.star ((obsA T Γ m O).star F)))
      (𝓔.seq 𝓔.fork (𝓔.par ε₁ (𝓔.seq ε₂ (𝓔.seq 𝓔.joinAny ε))))) :=
  CDerRev.proof_parObs hlaw μ hP hP' hb h₁ h₂ hr

end Ref

end SSA
