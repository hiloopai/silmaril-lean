module

public import Silmaril.SSA.LexEquations.Region.Thms

/-!
# Annotated hypotheses on Neel Krishnaswami's lexical syntax

New two-effect account of Figures 8–12 and Lemma 3.2 of Ghalayini and
Krishnaswami, *The Denotational Semantics of SSA*. See *ssa-v2*,
`notes/ssa.md` §§2.1, 5 point 4, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Binder clauses follow `lean/SSA/Iter/Syntax.lean` and `lean/SSA/Lex/Subst.lean`.
-/

@[expose] public section

namespace SSA.LexEquations

variable {S : Sig} {Γ Δ : Ctx S} {A : S.Ty}

/-- Effect annotations on the existing typed variable positions. -/
def Bounds (Γ : Ctx S) := ∀ ⦃A : S.Ty⦄, Var Γ A → Eff

/-- The lexical presentation uses this annotation. -/
def Bounds.values (Γ : Ctx S) : Bounds Γ := fun _ _ => .pure

/-- Local binders introduce values even when their scrutinee is impure. -/
def Bounds.lift (γ : Bounds Γ) : Bounds (A :: Γ)
  | _, .z => .pure
  | _, .s x => γ x

/-- The additional typing obligation when free variables carry effects. -/
def Scoped : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Bounds Γ → Tm S ε Γ A → Prop
  | ε, _, _, γ, .var x => γ x = .pure ∨ ε = .imp
  | _, _, _, γ, .pop _ a => Scoped γ a
  | _, _, _, γ, .eop _ a => Scoped γ a
  | _, _, _, γ, .let_ a b => Scoped γ a ∧ Scoped γ.lift b
  | _, _, _, _, .unit => True
  | _, _, _, γ, .pair a b => Scoped γ a ∧ Scoped γ b
  | _, _, _, γ, .letpair a b => Scoped γ a ∧ Scoped γ.lift.lift b
  | _, _, _, γ, .inl a => Scoped γ a
  | _, _, _, γ, .inr a => Scoped γ a
  | _, _, _, γ, .case a l r => Scoped γ a ∧ Scoped γ.lift l ∧ Scoped γ.lift r
  | _, _, _, γ, .abort a => Scoped γ a
  | _, _, _, γ, .iter a b => Scoped γ a ∧ Scoped γ.lift b

/-- Check every expression at its declared effect, including branch arguments at bottom. -/
def ScopedRegion : {Γ L : Ctx S} → Bounds Γ → Rgn S Γ L → Prop
  | _, _, γ, .br _ a => Scoped γ a
  | _, _, γ, .let_ a r => Scoped γ a ∧ ScopedRegion γ.lift r
  | _, _, γ, .letpair a r => Scoped γ a ∧ ScopedRegion γ.lift.lift r
  | _, _, γ, .case a l r => Scoped γ a ∧ ScopedRegion γ.lift l ∧ ScopedRegion γ.lift r
  | _, _, γ, .wh _ r W =>
      ScopedRegion γ r ∧ ∀ ⦃A : S.Ty⦄ x, ScopedRegion γ.lift (W (A := A) x)

/-- Each image has the bound of its own slot. -/
def Images (γ : Bounds Γ) (Δ : Ctx S) :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), Tm S (γ x) Δ A

/-- Move a typed image to the occurrence's effect bound. -/
def promote : {ε δ : Eff} → Tm S ε Δ A → (ε = .pure ∨ δ = .imp) → Tm S δ Δ A
  | .pure, _, v, _ => v.up
  | .imp, .imp, a, _ => a
  | .imp, .pure, _, h => False.elim (by cases h <;> contradiction)

namespace Images

variable {γ : Bounds Γ}

/-- Embed a value substitution at arbitrary slot bounds. -/
def ofSubst (γ : Bounds Γ) (σ : Subst Γ Δ) : Images γ Δ := fun _ x => (σ x).up

/-- Keep the new slot fixed and weaken old images. -/
def lift (σ : Images γ Δ) : Images (γ.lift (A := A)) (A :: Δ)
  | _, .z => .var .z
  | _, .s x => (σ x).wk

/-- Target annotations are respected by each image. -/
def Typed (σ : Images γ Δ) (δ : Bounds Δ) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), Scoped δ (σ x)

/-- Pointwise expression equality in the chosen fragment. -/
def Agree (F : Fragment) (σ θ : Images γ Δ) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), ExprEq F (widen (σ x)) (widen (θ x))

/-- Syntactic replacement evaluates an impure image at each occurrence. -/
def term {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} {γ : Bounds Γ}
    (σ : Images γ Δ) (a : Tm S ε Γ A) : Scoped γ a → Tm S ε Δ A :=
  match a with
  | .var x => fun h => promote (σ x) h
  | .pop p a => fun h => .pop p (σ.term a h)
  | .eop f a => fun h => .eop f (σ.term a h)
  | .let_ a b => fun h => .let_ (σ.term a h.1) (σ.lift.term b h.2)
  | .unit => fun _ => .unit
  | .pair a b => fun h => .pair (σ.term a h.1) (σ.term b h.2)
  | .letpair a b => fun h => .letpair (σ.term a h.1) (σ.lift.lift.term b h.2)
  | .inl a => fun h => .inl (σ.term a h)
  | .inr a => fun h => .inr (σ.term a h)
  | .case a l r => fun h => .case (σ.term a h.1) (σ.lift.term l h.2.1) (σ.lift.term r h.2.2)
  | .abort a => fun h => .abort (σ.term a h)
  | .iter a b => fun h => .iter (σ.term a h.1) (σ.lift.term b h.2)

/-- The entry sees the ambient substitution. Each block retains its parameter. -/
def region {Γ Δ L : Ctx S} {γ : Bounds Γ}
    (σ : Images γ Δ) (r : Rgn S Γ L) : ScopedRegion γ r → Rgn S Δ L :=
  match r with
  | .br x a => fun h => .br x (σ.term a h)
  | .let_ a r => fun h => .let_ (σ.term a h.1) (σ.lift.region r h.2)
  | .letpair a r => fun h => .letpair (σ.term a h.1) (σ.lift.lift.region r h.2)
  | .case a l r => fun h =>
      .case (σ.term a h.1) (σ.lift.region l h.2.1) (σ.lift.region r h.2.2)
  | .wh N r W => fun h => .wh N (σ.region r h.1) fun _ x => σ.lift.region (W x) (h.2 x)

/-- Compose simultaneous substitutions in diagram order. -/
def comp {Θ : Ctx S} {δ : Bounds Δ} (σ : Images γ Δ) (θ : Images δ Θ)
    (h : σ.Typed δ) : Images γ Θ :=
  fun _ x => θ.term (σ x) (h x)

/-- Substitute under the parameter of each label. -/
def labels {L K : Ctx S} (σ : Images γ Δ) (τ : Rgn.LSubst S Γ L K)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var L A), ScopedRegion γ.lift (τ x)) : Rgn.LSubst S Δ L K :=
  fun _ x => σ.lift.region (τ x) (h x)

end Images

end SSA.LexEquations
