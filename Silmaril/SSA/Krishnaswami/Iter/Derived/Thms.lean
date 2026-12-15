module

public import Silmaril.SSA.Krishnaswami.Iter.Derived.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Iter.Derived

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

/-! ## Closure under renaming (proofs.md §0.4) -/

/-- The theory is closed under renaming. -/
theorem ren {Γ Δ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a') (ρ : Ren Γ Δ) :
    Eqv (a.ren ρ) (a'.ren ρ) :=
  proof_ren h ρ

/-- The theory is closed under weakening. -/
theorem wk {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a') :
    Eqv (a.wk (B := B)) a'.wk :=
  proof_wk h

/-- The theory is closed under weakening under a binder. -/
theorem wk₁ {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp (B :: Γ) A} (h : Eqv a a') :
    Eqv (a.wk₁ (C := C)) a'.wk₁ :=
  proof_wk₁ h

/-- The theory is closed under weakening by two variables under a binder. -/
theorem wk₁₂ {Γ : Ctx S} {A B C D : S.Ty} {a a' : Tm S .imp (B :: Γ) A} (h : Eqv a a') :
    Eqv (a.wk₁₂ (C := C) (D := D)) a'.wk₁₂ :=
  h.ren _

/-! ## Closure under pure substitution -/

/-- The theory is closed under simultaneous substitution of pure terms. -/
theorem subst {Γ Δ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a') (σ : Subst Γ Δ) :
    Eqv (a.subst σ) (a'.subst σ) :=
  proof_subst h σ

/-- Substituting one pure term preserves provable equality. -/
theorem subst₁ {Γ : Ctx S} {A B : S.Ty} {b b' : Tm S .imp (A :: Γ) B} (h : Eqv b b')
    (v : Tm S .pure Γ A) : Eqv (b.subst₁ v) (b'.subst₁ v) :=
  h.subst _

/-- `substTop` by one pure term preserves provable equality. -/
theorem substTop {Γ : Ctx S} {A A' B : S.Ty} {b b' : Tm S .imp (A' :: Γ) B} (h : Eqv b b')
    (g : Tm S .pure (A :: Γ) A') : Eqv (b.substTop g) (b'.substTop g) :=
  h.subst _

/-- Substituting two pure terms preserves provable equality. -/
theorem subst₂ {Γ : Ctx S} {A B C : S.Ty} {e e' : Tm S .imp (B :: A :: Γ) C} (h : Eqv e e')
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) : Eqv (e.subst₂ v w) (e'.subst₂ v w) :=
  h.subst _

/-! ## One-sided congruences -/

theorem let_congr_left {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a')
    (b : Tm S .imp (A :: Γ) B) : Eqv (let_ a b) (let_ a' b) :=
  .let_congr h (.refl b)

theorem let_congr_right {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A)
    {b b' : Tm S .imp (A :: Γ) B} (h : Eqv b b') : Eqv (let_ a b) (let_ a b') :=
  .let_congr (.refl a) h

theorem pair_congr_left {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a')
    (b : Tm S .imp Γ B) : Eqv (pair a b) (pair a' b) :=
  .pair_congr h (.refl b)

theorem pair_congr_right {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A) {b b' : Tm S .imp Γ B}
    (h : Eqv b b') : Eqv (pair a b) (pair a b') :=
  .pair_congr (.refl a) h

theorem letpair_congr_left {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp Γ (.prod A B)}
    (h : Eqv a a') (c : Tm S .imp (B :: A :: Γ) C) : Eqv (letpair a c) (letpair a' c) :=
  .letpair_congr h (.refl c)

theorem letpair_congr_right {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ (.prod A B))
    {c c' : Tm S .imp (B :: A :: Γ) C} (h : Eqv c c') : Eqv (letpair a c) (letpair a c') :=
  .letpair_congr (.refl a) h

/-- Congruence in the scrutinee of a `case`. -/
theorem case_congr_left {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp Γ (.sum A B)}
    (h : Eqv a a') (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    Eqv (case a b c) (case a' b c) :=
  .case_congr h (.refl b) (.refl c)

/-- Congruence in the branches of a `case`. -/
theorem case_congr_right {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ (.sum A B))
    {b b' : Tm S .imp (A :: Γ) C} {c c' : Tm S .imp (B :: Γ) C} (hb : Eqv b b')
    (hc : Eqv c c') : Eqv (case a b c) (case a b' c') :=
  .case_congr (.refl a) hb hc

theorem iter_congr_left {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a')
    (b : Tm S .imp (A :: Γ) (.sum B A)) : Eqv (iter a b) (iter a' b) :=
  .iter_congr h (.refl b)

theorem iter_congr_right {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A)
    {b b' : Tm S .imp (A :: Γ) (.sum B A)} (h : Eqv b b') : Eqv (iter a b) (iter a b') :=
  .iter_congr (.refl a) h

/-! ## `let` with a pure or variable right-hand side -/

/-- `let x = y; b ≈ [y/x]b` for a variable `y`. -/
theorem let_var {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) (b : Tm S .imp (A :: Γ) B) :
    Eqv (let_ (var x) b) (b.subst₁ (var x)) :=
  proof_let_var x b

/-- `let x' = x; b ≈ b`, where `b` is used with `x'` in place of its variable `x`. -/
theorem let_var_z {Γ : Ctx S} {A B : S.Ty} (b : Tm S .imp (A :: Γ) B) :
    Eqv (let_ (var .z) b.wk₁) b :=
  proof_let_var_z b

/-- `let x = v; b ≈ b` for pure `v`, when `x` is not free in `b`. -/
theorem let_pure_wk {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure Γ A) (b : Tm S .imp Γ B) :
    Eqv (let_ v.up b.wk) b :=
  (Eqv.let_beta v b.wk).trans_eq (subst₁_wk b v)

/-- `let x' = h; b ≈ [h/x']b` for pure `h` that may mention a new variable: let-β in the form
that produces `substTop`. -/
theorem let_pure_wk₁ {Γ : Ctx S} {A A' B : S.Ty} (h : Tm S .pure (A :: Γ) A')
    (b : Tm S .imp (A' :: Γ) B) : Eqv (let_ h.up b.wk₁) (b.substTop h) :=
  proof_let_pure_wk₁ h b

/-- `let x = ιl y; b ≈ [ιl y/x]b`. -/
theorem let_inl_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (let_ (inl (var .z)) b.wk₁) (b.substTop (inl (var .z))) :=
  proof_let_inl_var b

/-- `let x = ιr y; b ≈ [ιr y/x]b`. -/
theorem let_inr_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (let_ (inr (var .z)) b.wk₁) (b.substTop (inr (var .z))) :=
  proof_let_inr_var b

/-- `let w = (x, y); e ≈ [(x, y)/w]e`. -/
theorem let_pair_var {Γ : Ctx S} {A B C : S.Ty} (e : Tm S .imp (.prod A B :: Γ) C) :
    Eqv (let_ (pair (var (.s .z)) (var .z)) e.wk₁₂) (e.subst Subst.pair) :=
  proof_let_pair_var e

/-- `let x = (); b ≈ [()/x]b`. -/
theorem let_unit {Γ : Ctx S} {B : S.Ty} (b : Tm S .imp (.unit :: Γ) B) :
    Eqv (let_ unit b) (b.subst₁ unit) := by
  simpa only [Tm.up] using Eqv.let_beta .unit b

/-! ## Substituting provably equal pure terms (proofs.md 2.1(a)) -/

/-- proofs.md 2.1(a): if `v ≈ v'` are pure and `b ≈ b'` then `[v/x]b ≈ [v'/x]b'`. -/
theorem subst₁_congr {Γ : Ctx S} {A B : S.Ty} {v v' : Tm S .pure Γ A}
    {b b' : Tm S .imp (A :: Γ) B} (hv : Eqv (v.up : Tm S .imp Γ A) v'.up) (hb : Eqv b b') :
    Eqv (b.subst₁ v) (b'.subst₁ v') :=
  proof_subst₁_congr hv hb

/-- 2.1(a) for `substTop`: if `h ≈ h'` are pure and `b ≈ b'` then `[h/x']b ≈ [h'/x']b'`. -/
theorem substTop_congr {Γ : Ctx S} {A A' B : S.Ty} {h h' : Tm S .pure (A :: Γ) A'}
    {b b' : Tm S .imp (A' :: Γ) B} (hh : Eqv (h.up : Tm S .imp (A :: Γ) A') h'.up)
    (hb : Eqv b b') : Eqv (b.substTop h) (b'.substTop h') := by
  rw [substTop_eq, substTop_eq]
  exact subst₁_congr hh hb.wk₁

end Eqv

namespace SubstEqv

theorem refl {Γ Δ : Ctx S} (σ : Subst Γ Δ) : SubstEqv σ σ := fun _ _ => .refl _

theorem symm {Γ Δ : Ctx S} {σ σ' : Subst Γ Δ} (h : SubstEqv σ σ') : SubstEqv σ' σ :=
  fun _ x => (h x).symm

theorem trans {Γ Δ : Ctx S} {σ σ' σ'' : Subst Γ Δ} (h : SubstEqv σ σ') (h' : SubstEqv σ' σ'') :
    SubstEqv σ σ'' :=
  fun _ x => (h x).trans (h' x)

theorem cons {Γ Δ : Ctx S} {A : S.Ty} {σ σ' : Subst Γ Δ} {v v' : Tm S .pure Δ A}
    (h : SubstEqv σ σ') (hv : Eqv (v.up : Tm S .imp Δ A) v'.up) :
    SubstEqv (σ.cons v) (σ'.cons v')
  | _, .z => hv
  | _, .s x => h x

theorem lift {Γ Δ : Ctx S} {A : S.Ty} {σ σ' : Subst Γ Δ} (h : SubstEqv σ σ') :
    SubstEqv (σ.lift (A := A)) σ'.lift :=
  proof_lift h

end SubstEqv

namespace Eqv

/-- Pointwise provably equal substitutions give provably equal instances of one term. -/
theorem subst_congr_right : {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S .imp Γ A) →
    {σ σ' : Subst Γ Δ} → SubstEqv σ σ' → Eqv (a.subst σ) (a.subst σ') :=
  @proof_subst_congr_right S

/-- The general form of proofs.md 2.1(a): provably equal terms under pointwise provably equal
pure substitutions are provably equal. -/
theorem subst_congr {Γ Δ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} {σ σ' : Subst Γ Δ}
    (h : Eqv a a') (hσ : SubstEqv σ σ') : Eqv (a.subst σ) (a'.subst σ') :=
  (h.subst σ).trans (subst_congr_right a' hσ)

/-- Substituting provably equal pure terms for the two newest variables. -/
theorem subst₂_congr {Γ : Ctx S} {A B C : S.Ty} {v v' : Tm S .pure Γ A} {w w' : Tm S .pure Γ B}
    {e e' : Tm S .imp (B :: A :: Γ) C} (hv : Eqv (v.up : Tm S .imp Γ A) v'.up)
    (hw : Eqv (w.up : Tm S .imp Γ B) w'.up) (he : Eqv e e') :
    Eqv (e.subst₂ v w) (e'.subst₂ v' w') :=
  subst_congr he (((SubstEqv.refl _).cons hv).cons hw)

/-! ## β-rules with pure scrutinees -/

/-- `let (x, y) = (v, w); c ≈ [v/x, w/y]c` for pure `v`, `w`. -/
theorem pair_beta_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (c : Tm S .imp (B :: A :: Γ) C) : Eqv (letpair (pair v.up w.up) c) (c.subst₂ v w) :=
  proof_pair_beta_pure v w c

/-- `case ιl v {ιl x : b, ιr y : c} ≈ [v/x]b` for pure `v`. -/
theorem case_beta_l_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ A)
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    Eqv (case (inl v.up) b c) (b.subst₁ v) :=
  proof_case_beta_l_pure v b c

/-- `case ιr v {ιl x : b, ιr y : c} ≈ [v/y]c` for pure `v`. -/
theorem case_beta_r_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ B)
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    Eqv (case (inr v.up) b c) (c.subst₁ v) :=
  proof_case_beta_r_pure v b c

/-- `case ιl x {ιl x' : b, ιr y : c} ≈ b`, where `b` is used with `x'` in place of `x`. -/
theorem case_inl_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (A :: Γ) C)
    (c : Tm S .imp (B :: A :: Γ) C) : Eqv (case (inl (var .z)) b.wk₁ c) b := by
  have h := case_beta_l_pure (var .z) b.wk₁ c
  simp only [Tm.up, wk₁_subst₁_var] at h
  exact h

/-- `case ιr y {ιl x : b, ιr y' : c} ≈ c`, where `c` is used with `y'` in place of `y`. -/
theorem case_inr_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (A :: B :: Γ) C)
    (c : Tm S .imp (B :: Γ) C) : Eqv (case (inr (var .z)) b c.wk₁) c := by
  have h := case_beta_r_pure (var .z) b c.wk₁
  simp only [Tm.up, wk₁_subst₁_var] at h
  exact h

/-! ## Strong η-rules (proofs.md 2.1(c), (d), (e)) and 2.1(f) -/

/-- proofs.md 2.1(c): `let (x, y) = v; [(x, y)/w]e ≈ [v/w]e` for pure `v`. -/
theorem letpair_eta_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ (.prod A B))
    (e : Tm S .imp (.prod A B :: Γ) C) :
    Eqv (letpair v.up (e.subst Subst.pair)) (e.subst₁ v) :=
  proof_letpair_eta_pure v e

/-- proofs.md 2.1(d): `case v {ιl x : [ιl x/w]e, ιr y : [ιr y/w]e} ≈ [v/w]e` for pure `v`. -/
theorem case_eta_pure {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (e : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (case v.up (e.substTop (inl (var .z))) (e.substTop (inr (var .z)))) (e.subst₁ v) :=
  proof_case_eta_pure v e

/-- proofs.md 2.1(e), first part: a pure `v : 0` satisfies `v ≈ abort v` at type `0`. -/
theorem zero_eta_self {Γ : Ctx S} (v : Tm S .pure Γ .zero) :
    Eqv (v.up : Tm S .imp Γ .zero) (abort v.up) :=
  proof_zero_eta_self v

/-- proofs.md 2.1(e), second part: for pure `v : 0`, `abort v ≈ [v/w]e` for every `e` with
`w : 0`. -/
theorem zero_eta_pure {Γ : Ctx S} {C : S.Ty} (v : Tm S .pure Γ .zero)
    (e : Tm S .imp (.zero :: Γ) C) : Eqv (abort v.up) (e.subst₁ v) :=
  proof_zero_eta_pure v e

/-- proofs.md 2.1(f): `let z = abort a; d ≈ abort a`. -/
theorem let_abort {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ .zero) (d : Tm S .imp (A :: Γ) B) :
    Eqv (let_ (abort a) d) (abort a) :=
  proof_let_abort a d

/-! ### The η-rules at a variable

The instances of 2.1(c), (d), (e) where the pure term is the newest variable.  These are the
forms in which the rules meet the translation `D` (proofs.md §6.5, §6.7). -/

/-- `let (x, y) = w; [(x, y)/w]e ≈ e`. -/
theorem letpair_eta_var {Γ : Ctx S} {A B C : S.Ty} (e : Tm S .imp (.prod A B :: Γ) C) :
    Eqv (letpair (var .z) (e.wk₁.subst Subst.pair)) e := by
  have h := letpair_eta_pure (var .z) e.wk₁
  simp only [Tm.up, wk₁_subst₁_var] at h
  exact h

/-- `case w {ιl x : [ιl x/w]e, ιr y : [ιr y/w]e} ≈ e`. -/
theorem case_eta_var {Γ : Ctx S} {A B C : S.Ty} (e : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (case (var .z) (e.substTop (inl (var .z))).wk₁ (e.substTop (inr (var .z))).wk₁) e :=
  proof_case_eta_var e

/-- `e ≈ abort w` for every `e` with `w : 0`. -/
theorem zero_eta_var {Γ : Ctx S} {C : S.Ty} (e : Tm S .imp (.zero :: Γ) C) :
    Eqv e (abort (var .z)) := by
  have h := zero_eta_pure (var .z) e.wk₁
  simp only [Tm.up, wk₁_subst₁_var] at h
  exact h.symm

/-- `let w = a; case w {ιl x : ιl x, ιr y : ιr y} ≈ a`. -/
theorem let_case_eta {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ (.sum A B)) :
    Eqv (let_ a (case (var .z) (inl (var .z)) (inr (var .z)))) a :=
  (Eqv.let_congr (.refl a) (.case_eta (var .z))).trans (.let_eta a)

/-- `let w = a; let (x, y) = w; (x, y) ≈ a`. -/
theorem let_letpair_eta {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ (.prod A B)) :
    Eqv (let_ a (letpair (var .z) (pair (var (.s .z)) (var .z)))) a :=
  (Eqv.let_congr (.refl a) (.pair_eta (var .z))).trans (.let_eta a)

/-! ## The binding rules under a `let` (for proofs.md §6.7)

`let y = E[a]; c ≈ let z = a; let y = E[z]; c`: a binding rule followed by let-assoc. -/

/-- If `e ≈ let z = a; e'` then `let y = e; c ≈ let z = a; let y = e'; c`. -/
theorem let_of_bind {Γ : Ctx S} {A B C : S.Ty} {a : Tm S .imp Γ A} {e : Tm S .imp Γ B}
    {e' : Tm S .imp (A :: Γ) B} (h : Eqv e (let_ a e')) (c : Tm S .imp (B :: Γ) C) :
    Eqv (let_ e c) (let_ a (let_ e' c.wk₁)) :=
  (Eqv.let_congr h (.refl c)).trans (.let_assoc a e' c)

theorem let_pop_bind {Γ : Ctx S} {C : S.Ty} (p : S.POp) (a : Tm S .imp Γ (S.psrc p))
    (c : Tm S .imp (S.ptrg p :: Γ) C) :
    Eqv (let_ (pop p a) c) (let_ a (let_ (pop p (var .z)) c.wk₁)) :=
  let_of_bind (.pop_bind p a) c

theorem let_eop_bind {Γ : Ctx S} {C : S.Ty} (f : S.EOp) (a : Tm S .imp Γ (S.esrc f))
    (c : Tm S .imp (S.etrg f :: Γ) C) :
    Eqv (let_ (eop f a) c) (let_ a (let_ (eop f (var .z)) c.wk₁)) :=
  let_of_bind (.eop_bind f a) c

theorem let_inl_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A)
    (c : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (let_ (inl a) c) (let_ a (let_ (inl (var .z)) c.wk₁)) :=
  let_of_bind (.inl_bind a) c

theorem let_inr_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ B)
    (c : Tm S .imp (.sum A B :: Γ) C) :
    Eqv (let_ (inr a) c) (let_ a (let_ (inr (var .z)) c.wk₁)) :=
  let_of_bind (.inr_bind a) c

theorem let_abort_bind {Γ : Ctx S} {A C : S.Ty} (a : Tm S .imp Γ .zero)
    (c : Tm S .imp (A :: Γ) C) :
    Eqv (let_ (abort a) c) (let_ a (let_ (abort (var .z)) c.wk₁)) :=
  let_of_bind (.abort_bind a) c

theorem let_case_bind {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S .imp Γ (.sum A B))
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
    Eqv (let_ (case a b c) d) (let_ a (let_ (case (var .z) b.wk₁ c.wk₁) d.wk₁)) :=
  let_of_bind (.case_bind a b c) d

theorem let_iter_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A)
    (b : Tm S .imp (A :: Γ) (.sum B A)) (c : Tm S .imp (B :: Γ) C) :
    Eqv (let_ (iter a b) c) (let_ a (let_ (iter (var .z) b.wk₁) c.wk₁)) :=
  let_of_bind (.iter_bind a b) c

theorem let_letpair_bind {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S .imp Γ (.prod A B))
    (c : Tm S .imp (B :: A :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
    Eqv (let_ (letpair a c) d)
      (let_ a (let_ (letpair (var .z) (c.ren Ren.wk.lift.lift)) d.wk₁)) :=
  let_of_bind (.letpair_bind a c) d

/-- `let z = (let (x, y) = a; c); d ≈ let w = a; let (x, y) = w; let z = c; d`: the form of the
`let (x, y)` clause of the round trip (proofs.md §6.7). -/
theorem let_letpair_bind' {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S .imp Γ (.prod A B))
    (c : Tm S .imp (B :: A :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
    Eqv (let_ (letpair a c) d)
      (let_ a (letpair (var .z) (let_ (c.ren Ren.wk.lift.lift)
        (d.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))) := by
  have h := (let_letpair_bind a c d).trans (.let_congr (.refl a) (.let_pair_assoc _ _ _))
  rwa [wk₁_wk₁₂] at h

/-- `let z = (a, b); c ≈ let x = a; let y = b; let z = (x, y); c`. -/
theorem let_pair_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp Γ B)
    (c : Tm S .imp (.prod A B :: Γ) C) :
    Eqv (let_ (pair a b) c)
      (let_ a (let_ b.wk (let_ (pair (var (.s .z)) (var .z)) c.wk₁₂))) := by
  have h := (let_of_bind (.pair_bind a b) c).trans
    (.let_congr (.refl a) (.let_assoc b.wk (pair (var (.s .z)) (var .z)) c.wk₁))
  rwa [wk₁_wk₁] at h

/-! ## Iteration started at a variable

The forms of iter-β and uniformity for a loop whose initial state is the newest variable, as in
the `fix` clause of `D` (proofs.md §6.5, fix-β and fix-unif). -/

/-- `iter x {ιr x' : b} ≈ case b {ιl y : y, ιr z : iter z {ιr x' : b}}`. -/
theorem iter_beta_var {Γ : Ctx S} {A B : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A)) :
    Eqv (iter (var .z) b.wk₁) (case b (var .z) (iter (var .z) b.wk₁₂)) :=
  proof_iter_beta_var b

/-- Uniformity for a loop started at the newest variable: if
`case b {ιl y : ιl y, ιr x : ιr h} ≈ [h/x']b'` for a pure `h`, then
`iter x {ιr x : b} ≈ iter h {ιr x' : b'}`. -/
theorem unif_var {Γ : Ctx S} {A A' B : S.Ty} (h : Tm S .pure (A :: Γ) A')
    (b : Tm S .imp (A :: Γ) (.sum B A)) (b' : Tm S .imp (A' :: Γ) (.sum B A'))
    (hyp : Eqv (case b (inl (var .z)) (inr h.up.wk₁)) (b'.substTop h)) :
    Eqv (iter (var .z) b.wk₁) (iter h.up b'.wk₁) :=
  proof_unif_var h b b' hyp

/-! ## 2.1(g): the value theory of λ_lab is derivable -/

/-- proofs.md 2.1(g) (and 6.5(i)): every value equation of λ_lab is derivable in λ_iter. -/
theorem of_VEqv {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (h : VEqv v v') :
    Eqv (v.up : Tm S .imp Γ A) v'.up :=
  proof_of_VEqv h

end Eqv

end SSA
