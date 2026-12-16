module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaDerived.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-- `fork` with the strongest pure assertion built in (decision 43): the child is typed at
`(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`, with `⌈P ∗ F⌉` "`P ∗ F` has a state", the least pure assertion that
`P ∗ F` entails.  A child typed with any pure `Φ` that `P ∗ F` entails is typed so, by `conseq`
(`Assn.IsPure.and_ceil_entails`). -/
theorem Graded.CDerOn.fork_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .fork) {P Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : Graded.CDerOn Sg 𝓔 Ax R (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Graded.CDerOn Sg 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hc hr

/-- `fork` with the strongest pure assertion built in, in the total mode. -/
theorem Graded.CDerOn.forkTotal_ceil {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : Graded.CDerOn Sg 𝓔 Ax R
      (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) εc))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg .tot L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Graded.CDerOn Sg 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hH hc hr

/-- `fork` at `Φ = ⊤`: the child is typed at `obs(n, ∅) ∗ P`, with no fact of the parent. -/
theorem Graded.CDerOn.fork_plain {R : Bool → CRuleD16 → Prop} (hf : R false .fork) (hq : R false .conseq)
    {P Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : Graded.CDerOn Sg 𝓔 Ax R (.reg .part (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsAD16 T Γ Q.lv ∅).star P.assn) εc))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Graded.CDerOn Sg 𝓔 Ax R
      (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hf AssnD16.isPure_top (fun _ _ _ => trivial) hP (.conseq hq .part hc fun _ _ hw => hw.1) hr

/-- `fork` at `Φ = ⊤`, in the total mode. -/
theorem Graded.CDerOn.forkTotal_plain {R : Bool → CRuleD16 → Prop} (hf : R false .forkTotal)
    (hq : R false .conseq)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : Graded.CDerOn Sg 𝓔 Ax R
      (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((obsAD16 T Γ Q.lv ∅).star P.assn) εc))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg .tot L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Graded.CDerOn Sg 𝓔 Ax R
      (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hf AssnD16.isPure_top (fun _ _ _ => trivial) hP hH
    (.conseq hq .tot hc fun _ _ hw => hw.1) hr

/-- cong-fork with the strongest pure assertion built in (equations.md 4.12): the children are
equal at `(obs(n, ∅) ∗ P) ∧ ⌈P ∗ F⌉`. -/
theorem Graded.CDerOn.congFork_ceil {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c c' : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil)))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk))) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf (AssnD16.isPure_ceil _) (AssnD16.entails_ceil _) hP hc hr

/-- cong-fork at `Φ = ⊤`: the children are equal at `obs(n, ∅) ∗ P`. -/
theorem Graded.CDerOn.congFork_plain {R : Bool → CRuleD16 → Prop} {b : Bool} (hf : R b .congFork)
    (hq : R b .eqConseq)
    {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx} {c c' : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((obsAD16 T Γ Q.lv ∅).star P.assn)))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk))) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F)) :=
  .congFork hf AssnD16.isPure_top (fun _ _ _ => trivial) hP
    (.eqConseq hq hc fun _ _ hw => hw.1) hr

end Ref

end SSA
