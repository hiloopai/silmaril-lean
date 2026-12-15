module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Eqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: the equational theory (notes §1.3, proofs.md §0.2)

`Eqv a a'` is the judgement `Γ ⊢ a ≈ a' : A`.  It relates two derivations of `Γ ⊢_⊤ - : A` with
the same context and type, so only well-typed equations can be stated.

Where the notes rely on the variable convention, the rules here weaken explicitly: a term that
moves under a binder is renamed.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm in
/-- `Γ ⊢ a ≈ a' : A`. -/
inductive Eqv : {Γ : Ctx S} → {A : S.Ty} → Tm S .imp Γ A → Tm S .imp Γ A → Prop
  /- equivalence -/
  | refl {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) : Eqv a a
  | symm {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} : Eqv a a' → Eqv a' a
  | trans {Γ : Ctx S} {A : S.Ty} {a a' a'' : Tm S .imp Γ A} : Eqv a a' → Eqv a' a'' → Eqv a a''
  /- congruence, one rule for each term former with subterms -/
  | pop_congr {Γ : Ctx S} (p : S.POp) {a a' : Tm S .imp Γ (S.psrc p)} :
      Eqv a a' → Eqv (pop p a) (pop p a')
  | eop_congr {Γ : Ctx S} (f : S.EOp) {a a' : Tm S .imp Γ (S.esrc f)} :
      Eqv a a' → Eqv (eop f a) (eop f a')
  | let_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} {b b' : Tm S .imp (A :: Γ) B} :
      Eqv a a' → Eqv b b' → Eqv (let_ a b) (let_ a' b')
  | pair_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} {b b' : Tm S .imp Γ B} :
      Eqv a a' → Eqv b b' → Eqv (pair a b) (pair a' b')
  | letpair_congr {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp Γ (.prod A B)}
      {c c' : Tm S .imp (B :: A :: Γ) C} :
      Eqv a a' → Eqv c c' → Eqv (letpair a c) (letpair a' c')
  | inl_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} :
      Eqv a a' → Eqv (inl (B := B) a) (inl a')
  | inr_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ B} :
      Eqv a a' → Eqv (inr (A := A) a) (inr a')
  | case_congr {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp Γ (.sum A B)}
      {b b' : Tm S .imp (A :: Γ) C} {c c' : Tm S .imp (B :: Γ) C} :
      Eqv a a' → Eqv b b' → Eqv c c' → Eqv (case a b c) (case a' b' c')
  | abort_congr {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ .zero} :
      Eqv a a' → Eqv (abort (A := A) a) (abort a')
  | iter_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A}
      {b b' : Tm S .imp (A :: Γ) (.sum B A)} :
      Eqv a a' → Eqv b b' → Eqv (iter a b) (iter a' b')
  /- let -/
  /-- `let x = a; x ≈ a` -/
  | let_eta {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) : Eqv (let_ a (var .z)) a
  /-- `let x = v; b ≈ [v/x]b` for pure `v` -/
  | let_beta {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure Γ A) (b : Tm S .imp (A :: Γ) B) :
      Eqv (let_ v.up b) (b.subst₁ v)
  /-- `let y = (let x = a; b); c ≈ let x = a; let y = b; c` -/
  | let_assoc {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) B)
      (c : Tm S .imp (B :: Γ) C) :
      Eqv (let_ (let_ a b) c) (let_ a (let_ b c.wk₁))
  /- binding: `E[a] ≈ let z = a; E[z]` -/
  | pop_bind {Γ : Ctx S} (p : S.POp) (a : Tm S .imp Γ (S.psrc p)) :
      Eqv (pop p a) (let_ a (pop p (var .z)))
  | eop_bind {Γ : Ctx S} (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) :
      Eqv (eop f a) (let_ a (eop f (var .z)))
  /-- `(a, b) ≈ let x = a; let y = b; (x, y)` -/
  | pair_bind {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp Γ B) :
      Eqv (pair a b) (let_ a (let_ b.wk (pair (var (.s .z)) (var .z))))
  | inl_bind {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A) :
      Eqv (inl (B := B) a) (let_ a (inl (var .z)))
  | inr_bind {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ B) :
      Eqv (inr (A := A) a) (let_ a (inr (var .z)))
  | letpair_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ (.prod A B))
      (c : Tm S .imp (B :: A :: Γ) C) :
      Eqv (letpair a c) (let_ a (letpair (var .z) (c.ren Ren.wk.lift.lift)))
  | case_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ (.sum A B))
      (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
      Eqv (case a b c) (let_ a (case (var .z) b.wk₁ c.wk₁))
  | abort_bind {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ .zero) :
      Eqv (abort (A := A) a) (let_ a (abort (var .z)))
  | iter_bind {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A)
      (b : Tm S .imp (A :: Γ) (.sum B A)) :
      Eqv (iter a b) (let_ a (iter (var .z) b.wk₁))
  /- unit -/
  /-- `v ≈ ()` for pure `v` of type `1` -/
  | unit_eta {Γ : Ctx S} (v : Tm S .pure Γ .unit) : Eqv v.up unit
  /- pairs -/
  /-- `let (x, y) = (a, b); c ≈ let x = a; let y = b; c` -/
  | pair_beta {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp Γ B)
      (c : Tm S .imp (B :: A :: Γ) C) :
      Eqv (letpair (pair a b) c) (let_ a (let_ b.wk c))
  /-- `let (x, y) = a; (x, y) ≈ a` -/
  | pair_eta {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ (.prod A B)) :
      Eqv (letpair a (pair (var (.s .z)) (var .z))) a
  /-- `let z = (let (x, y) = a; c); d ≈ let (x, y) = a; let z = c; d` -/
  | let_pair_assoc {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S .imp Γ (.prod A B))
      (c : Tm S .imp (B :: A :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
      Eqv (let_ (letpair a c) d) (letpair a (let_ c d.wk₁₂))
  /- sums -/
  /-- `case ιl a {ιl x : b, ιr y : c} ≈ let x = a; b` -/
  | case_beta_l {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) C)
      (c : Tm S .imp (B :: Γ) C) :
      Eqv (case (inl a) b c) (let_ a b)
  /-- `case ιr a {ιl x : b, ιr y : c} ≈ let y = a; c` -/
  | case_beta_r {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ B) (b : Tm S .imp (A :: Γ) C)
      (c : Tm S .imp (B :: Γ) C) :
      Eqv (case (inr a) b c) (let_ a c)
  /-- `case a {ιl x : ιl x, ιr y : ιr y} ≈ a` -/
  | case_eta {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ (.sum A B)) :
      Eqv (case a (inl (var .z)) (inr (var .z))) a
  /-- `let z = case a {ιl x : b, ιr y : c}; d ≈ case a {ιl x : let z = b; d, ιr y : let z = c; d}` -/
  | let_case {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S .imp Γ (.sum A B))
      (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
      Eqv (let_ (case a b c) d) (case a (let_ b d.wk₁) (let_ c d.wk₁))
  /- empty -/
  /-- `let x = abort a; b ≈ let x = abort a; b'` -/
  | init {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ .zero) (b b' : Tm S .imp (A :: Γ) B) :
      Eqv (let_ (abort a) b) (let_ (abort a) b')
  /- iteration -/
  /-- `iter a {ιr x : b} ≈ let x = a; case b {ιl y : y, ιr z : iter z {ιr x : b}}` -/
  | iter_beta {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
      Eqv (iter a b) (let_ a (case b (var .z) (iter (var .z) b.wk₁₂)))
  /-- `let y = iter a {ιr x : b}; c ≈ iter a {ιr x : case b {ιl y : ιl c, ιr z : ιr z}}` -/
  | let_iter {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
      (c : Tm S .imp (B :: Γ) C) :
      Eqv (let_ (iter a b) c) (iter a (case b (inl c.wk₁) (inr (var .z))))
  /-- `iter a {ιr x : iter x {ιr y : b}} ≈ iter a {ιr y : case b {ιl x : x, ιr y : ιr y}}` -/
  | codiag {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A)
      (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) :
      Eqv (iter a (iter (var .z) b.wk₁)) (iter a (case b (var .z) (inr (var .z))))
  /-- uniformity: if `case b {ιl y : ιl y, ιr x : ιr h} ≈ [h/x']b'` for a pure `h`, then
  `iter a {ιr x : b} ≈ iter (let x = a; h) {ιr x' : b'}` -/
  | unif {Γ : Ctx S} {A A' B : S.Ty} (a : Tm S .imp Γ A) (h : Tm S .pure (A :: Γ) A')
      (b : Tm S .imp (A :: Γ) (.sum B A)) (b' : Tm S .imp (A' :: Γ) (.sum B A')) :
      Eqv (case b (inl (var .z)) (inr h.up.wk₁)) (b'.substTop h) →
      Eqv (iter a b) (iter (let_ a h.up) b')

@[inherit_doc] scoped infix:50 " ≈ " => Eqv

end SSA
