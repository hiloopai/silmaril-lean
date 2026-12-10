module

public import Silmaril.Logic.Isabelle.Logics.TypeTheorySyntax.Thms
public import Silmaril.Prelude.DeBruijn

@[expose] public section

/-! # The two syntactic sorts of Isabelle2026's CTT

There is no object universe. Individual variables are de Bruijn indices.
The Boolean index distinguishes actual unannotated syntax (`false`) from
the domain-annotated syntax used for comparison with set-theoretic MLTT.
-/

namespace Silmaril.Logic.Isabelle.Logics.CTT

inductive Kind where
  | tm | ty
  deriving DecidableEq

/-- The body of `split` and the step of `recN` bind two variables,
with the second argument at index zero. -/
inductive Expr : Bool → Kind → Type where
  | var {w} : ℕ → Expr w .tm
  | zero {w} : Expr w .tm
  | succ {w} : Expr w .tm → Expr w .tm
  | recN {w} : Expr w .tm → Expr w .tm → Expr w .tm → Expr w .tm
  | inl {w} : Expr w .tm → Expr w .tm
  | inr {w} : Expr w .tm → Expr w .tm
  | casesSum {w} : Expr w .tm → Expr w .tm → Expr w .tm → Expr w .tm
  | pair {w} : Expr w .tm → Expr w .tm → Expr w .tm
  | split {w} : Expr w .tm → Expr w .tm → Expr w .tm
  | lam : Expr false .tm → Expr false .tm
  | abs : Expr true .ty → Expr true .tm → Expr true .tm
  | app {w} : Expr w .tm → Expr w .tm → Expr w .tm
  | eq {w} : Expr w .tm
  | tt {w} : Expr w .tm
  | contr {w} : Expr w .tm → Expr w .tm
  | nat {w} : Expr w .ty
  | empty {w} : Expr w .ty
  | unit {w} : Expr w .ty
  | plus {w} : Expr w .ty → Expr w .ty → Expr w .ty
  | pi {w} : Expr w .ty → Expr w .ty → Expr w .ty
  | sigma {w} : Expr w .ty → Expr w .ty → Expr w .ty
  | id {w} : Expr w .ty → Expr w .tm → Expr w .tm → Expr w .ty
  deriving DecidableEq, Repr

abbrev Term (w : Bool) := Expr w .tm
abbrev Ty (w : Bool) := Expr w .ty

namespace Expr

variable {w : Bool} {k : Kind}

def fn : {w : Bool} → Ty w → Term w → Term w
  | false, _, b => .lam b
  | true, A, b => .abs A b

/-- These two Pure definitions in CTT.thy are expanded in the syntax. -/
abbrev fst (p : Term w) : Term w := .split p (.var 1)
abbrev snd (p : Term w) : Term w := .split p (.var 0)

def num : ℕ → Term w
  | 0 => .zero
  | n + 1 => .succ (num n)

def rename {w : Bool} {k : Kind} (r : ℕ → ℕ) : Expr w k → Expr w k
  | .var n => .var (r n)
  | .zero => .zero
  | .succ a => .succ (a.rename r)
  | .recN p a b => .recN (p.rename r) (a.rename r) (b.rename (DeBruijn.lift (DeBruijn.lift r)))
  | .inl a => .inl (a.rename r)
  | .inr b => .inr (b.rename r)
  | .casesSum p c d => .casesSum (p.rename r) (c.rename (DeBruijn.lift r)) (d.rename (DeBruijn.lift r))
  | .pair a b => .pair (a.rename r) (b.rename r)
  | .split p c => .split (p.rename r) (c.rename (DeBruijn.lift (DeBruijn.lift r)))
  | .lam b => .lam (b.rename (DeBruijn.lift r))
  | .abs A b => .abs (A.rename r) (b.rename (DeBruijn.lift r))
  | .app f a => .app (f.rename r) (a.rename r)
  | .eq => .eq
  | .tt => .tt
  | .contr a => .contr (a.rename r)
  | .nat => .nat
  | .empty => .empty
  | .unit => .unit
  | .plus A B => .plus (A.rename r) (B.rename r)
  | .pi A B => .pi (A.rename r) (B.rename (DeBruijn.lift r))
  | .sigma A B => .sigma (A.rename r) (B.rename (DeBruijn.lift r))
  | .id A a b => .id (A.rename r) (a.rename r) (b.rename r)

def liftSub (σ : ℕ → Term w) : ℕ → Term w
  | 0 => .var 0
  | i + 1 => (σ i).rename Nat.succ

def subst {w : Bool} {k : Kind} (σ : ℕ → Term w) : Expr w k → Expr w k
  | .var n => σ n
  | .zero => .zero
  | .succ a => .succ (a.subst σ)
  | .recN p a b => .recN (p.subst σ) (a.subst σ) (b.subst (liftSub (liftSub σ)))
  | .inl a => .inl (a.subst σ)
  | .inr b => .inr (b.subst σ)
  | .casesSum p c d => .casesSum (p.subst σ) (c.subst (liftSub σ)) (d.subst (liftSub σ))
  | .pair a b => .pair (a.subst σ) (b.subst σ)
  | .split p c => .split (p.subst σ) (c.subst (liftSub (liftSub σ)))
  | .lam b => .lam (b.subst (liftSub σ))
  | .abs A b => .abs (A.subst σ) (b.subst (liftSub σ))
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .eq => .eq
  | .tt => .tt
  | .contr a => .contr (a.subst σ)
  | .nat => .nat
  | .empty => .empty
  | .unit => .unit
  | .plus A B => .plus (A.subst σ) (B.subst σ)
  | .pi A B => .pi (A.subst σ) (B.subst (liftSub σ))
  | .sigma A B => .sigma (A.subst σ) (B.subst (liftSub σ))
  | .id A a b => .id (A.subst σ) (a.subst σ) (b.subst σ)

/-- Discharge the newest binder. -/
def one (e : Expr w k) (a : Term w) : Expr w k :=
  e.subst fun | 0 => a | n + 1 => .var n

/-- Discharge two binders simultaneously, avoiding capture in both arguments. -/
def two (e : Expr w k) (a b : Term w) : Expr w k :=
  e.subst fun | 0 => b | 1 => a | n + 2 => .var n

/-- Evaluate a one-variable motive under `n` extra local assumptions. -/
def fibre (C : Ty w) (n : ℕ) (v : Term w) : Ty w :=
  C.subst fun | 0 => v | i + 1 => .var (i + n)

/-- Forget domains on abstractions, including those inside type indices. -/
def erase {w : Bool} {k : Kind} : Expr w k → Expr false k
  | .var n => .var n
  | .zero => .zero
  | .succ a => .succ a.erase
  | .recN p a b => .recN p.erase a.erase b.erase
  | .inl a => .inl a.erase
  | .inr b => .inr b.erase
  | .casesSum p c d => .casesSum p.erase c.erase d.erase
  | .pair a b => .pair a.erase b.erase
  | .split p c => .split p.erase c.erase
  | .lam b => .lam b.erase
  | .abs _ b => .lam b.erase
  | .app f a => .app f.erase a.erase
  | .eq => .eq
  | .tt => .tt
  | .contr a => .contr a.erase
  | .nat => .nat
  | .empty => .empty
  | .unit => .unit
  | .plus A B => .plus A.erase B.erase
  | .pi A B => .pi A.erase B.erase
  | .sigma A B => .sigma A.erase B.erase
  | .id A a b => .id A.erase a.erase b.erase

def quote {w : Bool} {k : Kind} : Expr w k → Quote
  | .var n => .fork (.atom 0) (.atom n)
  | .zero => .atom 1
  | .succ a => .fork (.atom 2) a.quote
  | .recN p a b => .fork (.atom 3) (.fork p.quote (.fork a.quote b.quote))
  | .inl a => .fork (.atom 4) a.quote
  | .inr b => .fork (.atom 5) b.quote
  | .casesSum p c d => .fork (.atom 6) (.fork p.quote (.fork c.quote d.quote))
  | .pair a b => .fork (.atom 7) (.fork a.quote b.quote)
  | .split p c => .fork (.atom 8) (.fork p.quote c.quote)
  | .lam b => .fork (.atom 9) b.quote
  | .abs A b => .fork (.atom 10) (.fork A.quote b.quote)
  | .app f a => .fork (.atom 11) (.fork f.quote a.quote)
  | .eq => .atom 12
  | .tt => .atom 13
  | .contr a => .fork (.atom 14) a.quote
  | .nat => .atom 15
  | .empty => .atom 16
  | .unit => .atom 17
  | .plus A B => .fork (.atom 18) (.fork A.quote B.quote)
  | .pi A B => .fork (.atom 19) (.fork A.quote B.quote)
  | .sigma A B => .fork (.atom 20) (.fork A.quote B.quote)
  | .id A a b => .fork (.atom 21) (.fork A.quote (.fork a.quote b.quote))

end Expr

/-- Each entry of the telescope is relative to its older tail. -/
inductive Judgment (w : Bool) where
  | form (Γ : List (Ty w)) (A : Ty w)
  | eqtype (Γ : List (Ty w)) (A B : Ty w)
  | elem (Γ : List (Ty w)) (a : Term w) (A : Ty w)
  | eqelem (Γ : List (Ty w)) (a b : Term w) (A : Ty w)
  | reduce (Γ : List (Ty w)) (a b : Term w)
  deriving DecidableEq, Repr

namespace Judgment

variable {w : Bool}

def erase : Judgment w → Judgment false
  | .form Γ A => .form (Γ.map Expr.erase) A.erase
  | .eqtype Γ A B => .eqtype (Γ.map Expr.erase) A.erase B.erase
  | .elem Γ a A => .elem (Γ.map Expr.erase) a.erase A.erase
  | .eqelem Γ a b A => .eqelem (Γ.map Expr.erase) a.erase b.erase A.erase
  | .reduce Γ a b => .reduce (Γ.map Expr.erase) a.erase b.erase

def weaken (B : Ty w) : Judgment w → Judgment w
  | .form Γ A => .form (B :: Γ) (A.rename Nat.succ)
  | .eqtype Γ A C => .eqtype (B :: Γ) (A.rename Nat.succ) (C.rename Nat.succ)
  | .elem Γ a A => .elem (B :: Γ) (a.rename Nat.succ) (A.rename Nat.succ)
  | .eqelem Γ a b A => .eqelem (B :: Γ) (a.rename Nat.succ) (b.rename Nat.succ) (A.rename Nat.succ)
  | .reduce Γ a b => .reduce (B :: Γ) (a.rename Nat.succ) (b.rename Nat.succ)

/-- Tags 0 through 2 are reserved for Cube. -/
def quote : Judgment w → Quote
  | .form Γ A => .fork (.atom 3) (.fork (Quote.list Expr.quote Γ) A.quote)
  | .eqtype Γ A B => .fork (.atom 4) (.fork (Quote.list Expr.quote Γ) (.fork A.quote B.quote))
  | .elem Γ a A => .fork (.atom 5) (.fork (Quote.list Expr.quote Γ) (.fork a.quote A.quote))
  | .eqelem Γ a b A =>
    .fork (.atom 6) (.fork (Quote.list Expr.quote Γ) (.fork a.quote (.fork b.quote A.quote)))
  | .reduce Γ a b => .fork (.atom 7) (.fork (Quote.list Expr.quote Γ) (.fork a.quote b.quote))

end Judgment
end Silmaril.Logic.Isabelle.Logics.CTT
