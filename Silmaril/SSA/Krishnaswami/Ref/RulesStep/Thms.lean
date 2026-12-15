module

public import Silmaril.SSA.Krishnaswami.Ref.RulesStep.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ref.RulesStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/RulesStep.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- A representative of an outcome can be moved off any finite set, by a permutation that
fixes a set containing the names of the outcome. -/
theorem Nom.Res.move_rep {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]
    {B : Finset 𝔸} {x : X} (F D : Finset 𝔸) (hB : Disjoint B F)
    (hs : supp (Res.mk B x) ⊆ F) :
    ∃ ρ : FinPerm 𝔸, (∀ a ∈ F, ρ a = a) ∧ Disjoint (B.map ρ.toEmbedding) D ∧
      Res.mk B x = Res.mk (B.map ρ.toEmbedding) (ρ • x) :=
  Nom.Res.proof_move_rep F D hB hs

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- An action followed by a continuation, or a ghost step followed by one.  The step has
the effect `ε₁` by itself, and the continuation has `ε`, which covers the labels it jumps to. -/
theorem holds_step {m : Mode} {ε₁ ε : Fx} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {X : Type}
    [Nominal 𝔸 X] {c : I.T X} {r : RTm I (A :: Γ) l .reg} {P' : Assn I (A :: Γ)} (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) {Pre : Set W}
    (hstep : I.M.Holds m ε₁ (supp γ) c Pre {q | q.2 ∈ P'.sat (γ, j q.1)})
    (hr : ValidReg m L.wk r P' ε) :
    I.M.HoldsL m (ε₁.both ε) (supp γ) (Tree.bind c fun x => r.den (γ, j x)) Pre (L.post γ)
      L.fx :=
  proof_holds_step hE hI hW1 γ j hj hc hstep hr

/-! ### Supports of the first step -/

omit hE hI hW1 in
theorem supports_act {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.act f (I.val v γ)) :=
  proof_supports_act v γ

omit hE hI hW1 in
theorem supports_inhale {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.inhale A (P.fam γ)) :=
  proof_supports_inhale P γ

omit hE hI hW1 in
theorem supports_exhale {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.exhale A (P.fam γ)) :=
  proof_supports_exhale P γ

omit hE hI hW1 in
theorem supports_observe {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.observe A (P.fam γ)) :=
  proof_supports_observe P γ

omit hE hI hW1 in
/-- The postcondition `{ (a, h) | h ∈ ⟦P'⟧_(γ, j a) }` is supported by the names of `γ`. -/
theorem supports_postOf {A : S.Ty} {X : Type} [Nominal 𝔸 X] (P' : Assn I (A :: Γ)) (γ : I.env Γ)
    (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : X × W | q.2 ∈ P'.sat (γ, j q.1)} :=
  proof_supports_postOf P' γ j hj

variable {m : Mode} {ε : Fx} {l : S.LTy} {L : LTyR I Γ l}

/-! ### The ghost operations -/

theorem ValidReg.inhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (hr : ValidReg .part L.wk r (P.star F.wk) ε) :
    ValidReg .part L (.inhale A P r) F (Fx.none.both ε) :=
  ValidReg.proof_inhale hE hI hW1 hr

theorem ValidReg.exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : ValidReg m L.wk r (F.wk.and (Assn.eqTop e)) ε) :
    ValidReg m L (.exhale A P r) ((P.subst e).star F) (Fx.detNb.both ε) :=
  ValidReg.proof_exhale hE hI hW1 e hdet hr

theorem ValidReg.observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : ValidReg m L.wk r (((P.subst e).star F).wk.and (Assn.eqTop e)) ε) :
    ValidReg m L (.observe A P r) ((P.subst e).star F) (Fx.one.both ε) :=
  ValidReg.proof_observe hE hI hW1 e hfun hr

theorem ValidReg.new {P : Assn I Γ} {r : RTm I (.base I.loc :: Γ) l .reg}
    (hr : ValidReg m L.wk r (P.wk.and Assn.fresh) ε) :
    ValidReg m L (.new r) P (Fx.detNb.both ε) :=
  ValidReg.proof_new hE hI hW1 hr

/-! ### Actions -/

omit hE hI hW1 in
/-- Being disjoint from a finite set is kept by a permutation that fixes the set. -/
theorem disjoint_smul_of_fixes {X : Type} [Nominal 𝔸 X] {D₀ : Finset 𝔸} {π : FinPerm 𝔸}
    (hπ : ∀ c ∈ D₀, π c = c) {x : X} (h : Disjoint (supp (𝔸 := 𝔸) x) D₀) :
    Disjoint (supp (𝔸 := 𝔸) (π • x)) D₀ :=
  proof_disjoint_smul_of_fixes hπ h

omit hE in
/-- 4.5 (a), and the triple of an action. -/
theorem holds_act {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (a : I.ty (S.esrc f))
    (b : I.ty sp.G) {D₀ : Finset 𝔸} (hD : supp a ∪ supp b ⊆ D₀) :
    I.M.Holds m ⟨ro, det, True⟩ D₀ (I.act f a) (sp.pre a b)
      {q | q.2 ∈ sp.post a b q.1 ∧ (fr → Disjoint (supp q.1) D₀)} :=
  proof_holds_act hI hW1 sp hsp hro hdet a b hD

/-- op and its variant for a fresh action, before the continuation. -/
theorem holds_act_frame {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr)
    {ro det : Prop} (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (F : Assn I Γ) (γ : I.env Γ) :
    I.M.Holds m ⟨ro, det, True⟩ (supp γ) (I.act f (I.val v γ))
      (((sp.preAt v e).star F).sat γ)
      {q | q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} :=
  proof_holds_act_frame hE hI hW1 sp hsp hro hdet v e F γ

theorem ValidReg.op {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : Assn I Γ} {r : RTm I (S.etrg f :: Γ) l .reg}
    (hr : ValidReg m L.wk r ((sp.postAt v e).star F.wk) ε) :
    ValidReg m L (.op f v r) ((sp.preAt v e).star F) ((Fx.mk ro det True).both ε) :=
  ValidReg.proof_op hE hI hW1 sp hsp hro hdet v e hr

/-- op for an action whose result is fresh.  alloc-fresh is the instance at `alloc`. -/
theorem ValidReg.opFresh {f : S.EOp} (sp : Spec I f) (hsp : sp.Valid True) {ro det : Prop}
    (hro : ro → I.ReadOnly f) (hdet : det → I.Deterministic f) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : Assn I Γ} {r : RTm I (S.etrg f :: Γ) l .reg}
    (hr : ValidReg m L.wk r (((sp.postAt v e).star F.wk).and Assn.fresh) ε) :
    ValidReg m L (.op f v r) ((sp.preAt v e).star F) ((Fx.mk ro det True).both ε) :=
  ValidReg.proof_opFresh hE hI hW1 sp hsp hro hdet v e hr

end

end Ref

end SSA
