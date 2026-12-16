module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesStep.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.RulesStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/RulesStep.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- An action followed by a continuation, or a ghost step followed by one.  The step has
the effect `ε₁` by itself, and the continuation has `ε`, which covers the labels it jumps to. -/
theorem holds_stepD16 {m : Mode} {ε₁ ε : Fx} {l : S.LTy} {L : LTyRD16 I Γ l} {A : S.Ty} {X : Type}
    [Nominal 𝔸 X] {c : I.T X} {r : RTmD16 I (A :: Γ) l .reg} {P' : AssnD16 I (A :: Γ)} (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) {Pre : Set W}
    (hstep : I.M.Holds m ε₁ (supp γ) c Pre {q | q.2 ∈ P'.sat (γ, j q.1)})
    (hr : ValidRegD16 m L.wk r P' ε) :
    I.M.HoldsL m (ε₁.both ε) (supp γ) (Tree.bind c fun x => r.den (γ, j x)) Pre (L.post γ)
      L.fx :=
  proof_holds_stepD16 hE hI hW1 γ j hj hc hstep hr

/-! ### Supports of the first step -/

omit hE hI hW1 in
theorem supports_actD16 {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.act f (I.val v γ)) :=
  proof_supports_actD16 v γ

omit hE hI hW1 in
theorem supports_inhaleD16 {A : S.Ty} (P : AssnD16 I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.inhale A (P.fam γ)) :=
  proof_supports_inhaleD16 P γ

omit hE hI hW1 in
theorem supports_exhaleD16 {A : S.Ty} (P : AssnD16 I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.exhale A (P.fam γ)) :=
  proof_supports_exhaleD16 P γ

omit hE hI hW1 in
theorem supports_observeD16 {A : S.Ty} (P : AssnD16 I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.observe A (P.fam γ)) :=
  proof_supports_observeD16 P γ

omit hE hI hW1 in
/-- The postcondition `{ (a, h) | h ∈ ⟦P'⟧_(γ, j a) }` is supported by the names of `γ`. -/
theorem supports_postOfD16 {A : S.Ty} {X : Type} [Nominal 𝔸 X] (P' : AssnD16 I (A :: Γ)) (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : X × W | q.2 ∈ P'.sat (γ, j q.1)} :=
  proof_supports_postOfD16 P' γ j hj

variable {m : Mode} {ε : Fx} {l : S.LTy} {L : LTyRD16 I Γ l}

/-! ### The ghost operations -/

theorem ValidRegD16.inhale {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r : RTmD16 I (A :: Γ) l .reg} (hr : ValidRegD16 .part L.wk r (P.star F.wk) ε) :
    ValidRegD16 .part L (.inhale A P r) F (Fx.none.both ε) :=
  ValidRegD16.proof_inhale hE hI hW1 hr

theorem ValidRegD16.exhale {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r : RTmD16 I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : ValidRegD16 m L.wk r (F.wk.and (AssnD16.eqTop e)) ε) :
    ValidRegD16 m L (.exhale A P r) ((P.subst e).star F) (Fx.detNb.both ε) :=
  ValidRegD16.proof_exhale hE hI hW1 e hdet hr

theorem ValidRegD16.observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r : RTmD16 I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : ValidRegD16 m L.wk r (((P.subst e).star F).wk.and (AssnD16.eqTop e)) ε) :
    ValidRegD16 m L (.observe A P r) ((P.subst e).star F) (Fx.one.both ε) :=
  ValidRegD16.proof_observe hE hI hW1 e hfun hr

theorem ValidRegD16.new {P : AssnD16 I Γ} {r : RTmD16 I (.base I.loc :: Γ) l .reg}
    (hr : ValidRegD16 m L.wk r (P.wk.and AssnD16.fresh) ε) :
    ValidRegD16 m L (.new r) P (Fx.detNb.both ε) :=
  ValidRegD16.proof_new hE hI hW1 hr

omit hE in
/-- 4.5 (a), and the triple of an action. -/
theorem holds_actD16 {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (a : I.ty (S.esrc f))
    (b : I.ty sp.G) {D₀ : Finset 𝔸} (hD : supp a ∪ supp b ⊆ D₀) :
    I.M.Holds m ⟨ro, det, True⟩ D₀ (I.act f a) (sp.pre a b)
      {q | q.2 ∈ sp.post a b q.1 ∧ (fr → Disjoint (supp q.1) D₀)} :=
  proof_holds_actD16 hI hW1 sp hsp hro hdet a b hD

/-- op and its variant for a fresh action, before the continuation. -/
theorem holds_act_frameD16 {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr)
    {ro det : Prop} (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (F : AssnD16 I Γ) (γ : I.env Γ) :
    I.M.Holds m ⟨ro, det, True⟩ (supp γ) (I.act f (I.val v γ))
      (((sp.preAt v e).star F).sat γ)
      {q | q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} :=
  proof_holds_act_frameD16 hE hI hW1 sp hsp hro hdet v e F γ

theorem ValidRegD16.op {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : AssnD16 I Γ} {r : RTmD16 I (S.etrg f :: Γ) l .reg}
    (hr : ValidRegD16 m L.wk r ((sp.postAt v e).star F.wk) ε) :
    ValidRegD16 m L (.op f v r) ((sp.preAt v e).star F) ((Fx.mk ro det True).both ε) :=
  ValidRegD16.proof_op hE hI hW1 sp hsp hro hdet v e hr

/-- op for an action whose result is fresh.  alloc-fresh is the instance at `alloc`. -/
theorem ValidRegD16.opFresh {f : S.EOp} (sp : SpecD16 I f) (hsp : sp.Valid True) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : AssnD16 I Γ} {r : RTmD16 I (S.etrg f :: Γ) l .reg}
    (hr : ValidRegD16 m L.wk r (((sp.postAt v e).star F.wk).and AssnD16.fresh) ε) :
    ValidRegD16 m L (.op f v r) ((sp.preAt v e).star F) ((Fx.mk ro det True).both ε) :=
  ValidRegD16.proof_opFresh hE hI hW1 sp hsp hro hdet v e hr

end

end Ref

end SSA
