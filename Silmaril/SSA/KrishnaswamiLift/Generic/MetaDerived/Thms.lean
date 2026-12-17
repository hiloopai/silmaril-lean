module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaRen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaDerived

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaDerived.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}

/-- `fork` with the strongest pure assertion built in (decision 43): the child is typed at
`(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`, with `⌈P ∗ F⌉` "`P ∗ F` has a state", the least pure assertion that
`P ∗ F` entails.  A child typed with any pure `Φ` that `P ∗ F` entails is typed so, by `conseq`
(`Assn.IsPure.and_ceil_entails`). -/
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

/-- `fork` with the strongest pure assertion built in, in the total mode. -/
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

/-- `fork` at `Φ = ⊤`: the child is typed at `obs(n, ∅) ∗ P`, with no fact of the parent. -/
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

/-- `fork` at `Φ = ⊤`, in the total mode. -/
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

/-- cong-fork with the strongest pure assertion built in (equations.md 4.12): the children are
equal at `(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`. -/
theorem CDerOn.congFork_ceil {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx} {c c' : CTm T Γ ξ (.arr .unit) .reg}
    {r r' : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn 𝒪 𝓔 Ax R (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil)))
    (hr : CDerOn 𝒪 𝓔 Ax R (.eqReg b L.wk r r' ((handle (.var .z) Q.wk).star F.wk))) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf (Assn.isPure_ceil _) (Assn.entails_ceil _) hP hc hr

/-- cong-fork at `Φ = ⊤`: the children are equal at `obs(n, ∅) ∗ P`. -/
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

/-- `fork`, as syntax.md 3.11 writes it, in both modes: the child ends with the lockset `∅` and is
typed with a pure `Φ` that the precondition entails, and in the total mode `P` has no held cell. -/
theorem CDer.forkBoth (μ : Mode) {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDer 𝒪 𝓔 Ax (.reg μ (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDer 𝒪 𝓔 Ax (.reg μ L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDer 𝒪 𝓔 Ax (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  Proofs.CDer.forkBoth μ hΦ hent hP hP' hc hr

/-- **(S14), `spawn`.**

```
Γ ; P ∗ F ⊢ Φ        Φ pure
Γ | k' : (z : 1) ⇒ obs(n, ∅) ! φ ⊢ c : (obs(n, ∅) ∗ P) ∧ Φ ! ε_c        Γ | k : L ⊢ r : F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P)
Γ | k : L ⊢ spawn (k'. c); r : P ∗ F ! ⟨fork⟩ · (ε_c ∥ ⟨detach⟩ · ε)
```

`n` is the level of the formula for `emp`.  In the total mode `P` has no held cell. -/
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
  Proofs.CDer.spawn hlaw μ hΦ hent hP hP' hE hc hr

/-- `par`, from the typing of `join a; r` at the exit of the second thread.  The exit of the second
thread has the effect `1`; the rule `then` puts `⟨join(a)⟩ · ε` after it, and the rule `frame` puts
`handle(a, Q₁) ∗ F` beside it. -/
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
  Proofs.CDer.par_of_join hlaw μ hΦ hent hP hP' h₁ h₂ hj

/-- **(S14), `par`, in the partial mode.**

```
Γ ; P₁ ∗ P₂ ∗ F ⊢ Φ        Φ pure
Γ | k₁ : (z : 1) ⇒ obs(n, ∅) ∗ Q₁ ! φ ⊢ r₁ : (obs(n, ∅) ∗ P₁) ∧ Φ ! ε₁
Γ | k₂ : (z : 1) ⇒ Q₂ ! 1 ⊢ r₂ : P₂ ! ε₂        Γ | k : L ⊢ r : Q₁ ∗ Q₂ ∗ F ! ε
──────────────────────────────────────────────────────────────────────────── precise(P₁)
Γ | k : L ⊢ par (k₁. r₁) (k₂. r₂); r : P₁ ∗ P₂ ∗ F ! ⟨fork⟩ · (ε₁ ∥ ε₂ · ⟨join⟩ · ε)
``` -/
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
  Proofs.CDer.parObs hlaw μ hΦ hent hP hP' hb h₁ h₂ hr

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDer
export SSA.V2cf150ea.Ref.CDer (forkBoth par parObs par_of_join spawn)
end SSA.V60339516.Ref.CDer

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (congFork_ceil congFork_plain forkTotal_ceil forkTotal_plain fork_ceil
  fork_plain)
end SSA.V60339516.Ref.CDerOn
