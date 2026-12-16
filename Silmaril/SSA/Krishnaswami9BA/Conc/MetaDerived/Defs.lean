module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaDerived.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaDerived.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-- `spawn[P, E] (k'. c); r`, for a formula `E` for `emp`: the child is detached at once. -/
def CTm9BA.spawn (P E : FmlInD16 T Γ) (c : CTm9BA T Γ ξ (.arr .unit) .reg) (r : CTm9BA T Γ ξ l .reg) :
    CTm9BA T Γ ξ l .reg :=
  .fork P E c (.detach (.var .z) r.wk)

/-- `par[P₁, Q₁] (k₁. r₁) (k₂. r₂); r`: the second thread runs in the parent, and joins the first
at its exit. -/
def CTm9BA.par (P₁ Q₁ : FmlInD16 T Γ) (r₁ r₂ : CTm9BA T Γ ξ (.arr .unit) .reg) (r : CTm9BA T Γ ξ l .reg) :
    CTm9BA T Γ ξ l .reg :=
  .fork P₁ Q₁ r₁ (.slet (.lam (CTm9BA.join (.var .z) r.wk).wk) r₂.wk)

/-- The body of the exit of the second thread of `par` is `join a; r`, weakened twice. -/
theorem CTm9BA.par_eq (P₁ Q₁ : FmlInD16 T Γ) (r₁ r₂ : CTm9BA T Γ ξ (.arr .unit) .reg) (r : CTm9BA T Γ ξ l .reg)
    :
    CTm9BA.par P₁ Q₁ r₁ r₂ r =
      .fork P₁ Q₁ r₁ (.slet (.lam (.join (.var (.s .z)) r.wk.wk)) r₂.wk) := rfl

/-- `fork` with the strongest pure assertion built in (decision 43): the child is typed at
`(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`, with `⌈P ∗ F⌉` "`P ∗ F` has a state", the least pure assertion that
`P ∗ F` entails.  A child typed with any pure `Φ` that `P ∗ F` entails is typed so, by `conseq`
(`Assn.IsPure.and_ceil_entails`). -/
theorem CDerOn9BA.fork_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .fork) {P Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn9BA Sg 𝓔 Ax R (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg .part L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn9BA Sg 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hc hr

/-- `fork` with the strongest pure assertion built in, in the total mode. -/
theorem CDerOn9BA.forkTotal_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn9BA Sg 𝓔 Ax R
      (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg .tot L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn9BA Sg 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hH hc hr

/-- `fork` at `Φ = ⊤`: the child is typed at `obs(n, ∅) ∗ P`, with no fact of the parent. -/
theorem CDerOn9BA.fork_plain {R : Bool → CRuleD16 → Prop} (hf : R false .fork) (hq : R false .conseq)
    {P Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn9BA Sg 𝓔 Ax R (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsAD16 T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg .part L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn9BA Sg 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf AssnD16.isPure_top (fun _ _ _ => trivial) hP (.conseq hq .part hc fun _ _ hw => hw.1) hr

/-- `fork` at `Φ = ⊤`, in the total mode. -/
theorem CDerOn9BA.forkTotal_plain {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    (hq : R false .conseq)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn9BA Sg 𝓔 Ax R
      (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((obsAD16 T Γ Q.lv ∅).star P.assn) εc))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg .tot L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn9BA Sg 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf AssnD16.isPure_top (fun _ _ _ => trivial) hP hH
    (.conseq hq .tot hc fun _ _ hw => hw.1) hr

/-- cong-fork with the strongest pure assertion built in (equations.md 4.12): the children are
equal at `(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`. -/
theorem CDerOn9BA.congFork_ceil {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c c' : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn9BA Sg 𝓔 Ax R (.eqReg b (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil)))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.eqReg b L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk))) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hc hr

/-- cong-fork at `Φ = ⊤`: the children are equal at `obs(n, ∅) ∗ P`. -/
theorem CDerOn9BA.congFork_plain {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    (hq : R b .eqConseq)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c c' : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CDerOn9BA Sg 𝓔 Ax R (.eqReg b (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((obsAD16 T Γ Q.lv ∅).star P.assn)))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.eqReg b L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk))) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf AssnD16.isPure_top (fun _ _ _ => trivial) hP
    (.eqConseq hq hc fun _ _ hw => hw.1) hr

end Ref

end SSA
