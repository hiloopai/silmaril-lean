module

public import Silmaril.SSA.Krishnaswami.Iter.Derived.Thms

/-!
# Expression derivations for Neel Krishnaswami's lexical SSA

New intrinsic presentation of Ghalayini and Krishnaswami, *The Denotational
Semantics of SSA*, Figures 14–16, following Neel Krishnaswami, *ssa-v2*,
`notes/ssa.md` §§2.1, 2.7. Rule signatures adapt `lean/SSA/Iter/Eqv.lean`
at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LexEquations

variable {S : Sig} {Γ : Ctx S} {A : S.Ty}

/-- Upper bound on the syntax available throughout an expression proof. -/
inductive Fragment
  | value
  | paper
  | iter

/-- View either intrinsic typing derivation at the common upper bound. -/
def widen : {ε : Eff} → Tm S ε Γ A → Tm S .imp Γ A
  | .pure, a => a.up
  | .imp, a => a

/-- The value fragment has neither effectful instructions nor loops.
The paper admits both sorts of instructions, but no expression loops. -/
def Fragment.fits (F : Fragment) : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Prop
  | _, _, _, .var _ => True
  | _, _, _, .pop _ a => F.fits a
  | _, _, _, .eop _ a => F ≠ .value ∧ F.fits a
  | _, _, _, .let_ a b => F.fits a ∧ F.fits b
  | _, _, _, .unit => True
  | _, _, _, .pair a b => F.fits a ∧ F.fits b
  | _, _, _, .letpair a b => F.fits a ∧ F.fits b
  | _, _, _, .inl a => F.fits a
  | _, _, _, .inr a => F.fits a
  | _, _, _, .case a l r => F.fits a ∧ F.fits l ∧ F.fits r
  | _, _, _, .abort a => F.fits a
  | _, _, _, .iter _ _ => F = .iter

open Tm

/-- The generating expression equations. A step is usable only at a
bound that admits both endpoints. In particular β and terminal require purity. -/
inductive ExprRule : {Γ : Ctx S} → {A : S.Ty} → Tm S .imp Γ A → Tm S .imp Γ A → Prop
  | initial {Γ : Ctx S} {A : S.Ty} (x : Var Γ .zero) (a b : Tm S .imp Γ A) :
      ExprRule a b
  | terminal {Γ : Ctx S} (a b : Tm S .pure Γ .unit) : ExprRule a.up b.up
  | let_beta {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure Γ A) (b : Tm S .imp (A :: Γ) B) :
      ExprRule (let_ v.up b) (b.subst₁ v)
  | let_eta {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) : ExprRule (let_ a (var .z)) a
  | let_assoc {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) B)
      (c : Tm S .imp (B :: Γ) C) :
      ExprRule (let_ (let_ a b) c) (let_ a (let_ b c.wk₁))
  | let_pair_assoc {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S .imp Γ (.prod A B))
      (c : Tm S .imp (B :: A :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
      ExprRule (let_ (letpair a c) d) (letpair a (let_ c d.wk₁₂))
  | let_case {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S .imp Γ (.sum A B))
      (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) (d : Tm S .imp (C :: Γ) D) :
      ExprRule (let_ (case a b c) d) (case a (let_ b d.wk₁) (let_ c d.wk₁))
  | pair_beta {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp Γ B)
      (c : Tm S .imp (B :: A :: Γ) C) :
      ExprRule (letpair (pair a b) c) (let_ a (let_ b.wk c))
  | pair_eta {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ (.prod A B)) :
      ExprRule (letpair a (pair (var (.s .z)) (var .z))) a
  | letpair_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ (.prod A B))
      (c : Tm S .imp (B :: A :: Γ) C) :
      ExprRule (letpair a c) (let_ a (letpair (var .z) (c.ren Ren.wk.lift.lift)))
  | case_beta_l {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) C)
      (c : Tm S .imp (B :: Γ) C) :
      ExprRule (case (inl a) b c) (let_ a b)
  | case_beta_r {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ B) (b : Tm S .imp (A :: Γ) C)
      (c : Tm S .imp (B :: Γ) C) :
      ExprRule (case (inr a) b c) (let_ a c)
  | case_eta {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ (.sum A B)) :
      ExprRule (case a (inl (var .z)) (inr (var .z))) a
  | case_bind {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ (.sum A B))
      (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
      ExprRule (case a b c) (let_ a (case (var .z) b.wk₁ c.wk₁))
  | let_pop_bind {Γ : Ctx S} {C : S.Ty} (p : S.POp) (a : Tm S .imp Γ (S.psrc p))
      (c : Tm S .imp (S.ptrg p :: Γ) C) :
      ExprRule (let_ (pop p a) c) (let_ a (let_ (pop p (var .z)) c.wk₁))
  | let_eop_bind {Γ : Ctx S} {C : S.Ty} (f : S.EOp) (a : Tm S .imp Γ (S.esrc f))
      (c : Tm S .imp (S.etrg f :: Γ) C) :
      ExprRule (let_ (eop f a) c) (let_ a (let_ (eop f (var .z)) c.wk₁))
  | let_abort_bind {Γ : Ctx S} {A C : S.Ty} (a : Tm S .imp Γ .zero)
      (c : Tm S .imp (A :: Γ) C) :
      ExprRule (let_ (abort a) c) (let_ a (let_ (abort (var .z)) c.wk₁))

/-- Derivability at a fixed bound. Instruction congruence follows from
unary let and is deliberately absent. The last six rules require the
iteration extension, including its own recursive uniformity premise. -/
inductive ExprEq (F : Fragment) :
    {Γ : Ctx S} → {A : S.Ty} → Tm S .imp Γ A → Tm S .imp Γ A → Prop
  | step {Γ : Ctx S} {A : S.Ty} {a b : Tm S .imp Γ A} :
      ExprRule a b → F.fits a → F.fits b → ExprEq F a b
  | refl {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) : F.fits a → ExprEq F a a
  | symm {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} : ExprEq F a a' → ExprEq F a' a
  | trans {Γ : Ctx S} {A : S.Ty} {a a' a'' : Tm S .imp Γ A} : ExprEq F a a' → ExprEq F a' a'' → ExprEq F a a''
  | let_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} {b b' : Tm S .imp (A :: Γ) B} :
      ExprEq F a a' → ExprEq F b b' → ExprEq F (let_ a b) (let_ a' b')
  | pair_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} {b b' : Tm S .imp Γ B} :
      ExprEq F a a' → ExprEq F b b' → ExprEq F (pair a b) (pair a' b')
  | letpair_congr {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp Γ (.prod A B)}
      {c c' : Tm S .imp (B :: A :: Γ) C} :
      ExprEq F a a' → ExprEq F c c' → ExprEq F (letpair a c) (letpair a' c')
  | inl_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A} :
      ExprEq F a a' → ExprEq F (inl (B := B) a) (inl a')
  | inr_congr {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ B} :
      ExprEq F a a' → ExprEq F (inr (A := A) a) (inr a')
  | case_congr {Γ : Ctx S} {A B C : S.Ty} {a a' : Tm S .imp Γ (.sum A B)}
      {b b' : Tm S .imp (A :: Γ) C} {c c' : Tm S .imp (B :: Γ) C} :
      ExprEq F a a' → ExprEq F b b' → ExprEq F c c' → ExprEq F (case a b c) (case a' b' c')
  | abort_congr {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ .zero} :
      ExprEq F a a' → ExprEq F (abort (A := A) a) (abort a')
  | iter_congr (hf : F = .iter) {Γ : Ctx S} {A B : S.Ty} {a a' : Tm S .imp Γ A}
      {b b' : Tm S .imp (A :: Γ) (.sum B A)} :
      ExprEq F a a' → ExprEq F b b' → ExprEq F (iter a b) (iter a' b')
  | iter_bind (hf : F = .iter) {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A)
      (b : Tm S .imp (A :: Γ) (.sum B A)) :
      ExprEq F (iter a b) (let_ a (iter (var .z) b.wk₁))
  | iter_beta (hf : F = .iter) {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
      ExprEq F (iter a b) (let_ a (case b (var .z) (iter (var .z) b.wk₁₂)))
  | let_iter (hf : F = .iter) {Γ : Ctx S} {A B C : S.Ty} (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
      (c : Tm S .imp (B :: Γ) C) :
      ExprEq F (let_ (iter a b) c) (iter a (case b (inl c.wk₁) (inr (var .z))))
  | codiag (hf : F = .iter) {Γ : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A)
      (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) :
      ExprEq F (iter a (iter (var .z) b.wk₁)) (iter a (case b (var .z) (inr (var .z))))
  | unif (hf : F = .iter) {Γ : Ctx S} {A A' B : S.Ty} (a : Tm S .imp Γ A) (h : Tm S .pure (A :: Γ) A')
      (b : Tm S .imp (A :: Γ) (.sum B A)) (b' : Tm S .imp (A' :: Γ) (.sum B A')) :
      ExprEq F (case b (inl (var .z)) (inr h.up.wk₁)) (b'.substTop h) →
      ExprEq F (iter a b) (iter (let_ a h.up) b')

end SSA.LexEquations
