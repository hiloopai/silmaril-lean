module

public import Silmaril.SSA.IndexedProducts.Shapes
public import Silmaril.SSA.Isotope.LambdaSSA.Thms
public import Silmaril.SSA.Isotope.LetIter.Defs

/-!
# Finite arities for λSSA and LetIter

New presentations of the Isotope calculi following Jad Ghalayini and Neel
Krishnaswami. `Expr` and `Region` use ordinary de Bruijn indices, `Iter`
retains the locally nameless, scope-indexed variables of LetIter.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope
open IndexedProducts (fold)

universe u v w

export IndexedProducts (Profile Spelling)

variable {p : Profile} {k n : Nat} {Φ : Type u} {ν : Type v} {τ : Type w}

/-- Type codes for the common normalized instruction, variable and exit interfaces. -/
abbrev prodTy [ProductTypeFormers τ] (A : Fin k → τ) := fold unit product A
abbrev sumTy [CoproductTypeFormers τ] (A : Fin k → τ) := fold empty coprod A

/-- The final alternative requires no extra left tag. -/
def tag {X : Type u} (left right : X → X) : {k : Nat} → Fin k → X → X
  | 1, _, a => a
  | _ + 2, i, a => Fin.cases (left a) (fun j => right (tag left right j a)) i

/-- Follow the unique path to a field, evaluating the argument once. -/
def field {X : Type u} (fst snd : X → X) : {k : Nat} → Fin k → X → X
  | 1, _, a => a
  | _ + 2, i, a => Fin.cases (fst a) (fun j => field fst snd j (snd a)) i

/-- Two-field elimination binds the second field at zero and the first at one. -/
inductive Expr (p : Profile) (Φ : Type u)
  | var (i : Nat)
  | op (f : Φ) (a : Expr p Φ)
  | let₁ (a b : Expr p Φ)
  | tuple {k : Nat} (form : Spelling p k) (args : Fin k → Expr p Φ)
  | get {k : Nat} (form : Spelling p k) (i : Fin k) (a : Expr p Φ)
  | split (form : Spelling p 2) (a b : Expr p Φ)
  | inj {k : Nat} (form : Spelling p k) (i : Fin k) (a : Expr p Φ)
  | matchSum {k : Nat} (form : Spelling p k) (a : Expr p Φ) (arms : Fin k → Expr p Φ)

/-- Each case arm and CFG block binds one value. CFGs retain their native label scope. -/
inductive Region (p : Profile) (Φ : Type u)
  | br (label : Nat) (a : Expr p Φ)
  | let₁ (a : Expr p Φ) (body : Region p Φ)
  | split (form : Spelling p 2) (a : Expr p Φ) (body : Region p Φ)
  | matchSum {k : Nat} (form : Spelling p k) (a : Expr p Φ) (arms : Fin k → Region p Φ)
  | cfg (entry : Region p Φ) (k : Nat) (blocks : Fin k → Region p Φ)

/-- The iteration body receives the current state and returns an exit or a new state. -/
inductive Iter (p : Profile) (ν : Type v) (Φ : Type u) : Nat → Type (max u v)
  | fv {n : Nat} (x : ν) : Iter p ν Φ n
  | bv {n : Nat} (i : Fin n) : Iter p ν Φ n
  | op {n : Nat} (f : Φ) (a : Iter p ν Φ n) : Iter p ν Φ n
  | let₁ {n : Nat} (a : Iter p ν Φ n) (b : Iter p ν Φ (n + 1)) : Iter p ν Φ n
  | tuple {n k : Nat} (form : Spelling p k) (args : Fin k → Iter p ν Φ n) : Iter p ν Φ n
  | get {n k : Nat} (form : Spelling p k) (i : Fin k) (a : Iter p ν Φ n) : Iter p ν Φ n
  | split {n : Nat} (form : Spelling p 2) (a : Iter p ν Φ n) (b : Iter p ν Φ (n + 2)) : Iter p ν Φ n
  | inj {n k : Nat} (form : Spelling p k) (i : Fin k) (a : Iter p ν Φ n) : Iter p ν Φ n
  | matchSum {n k : Nat} (form : Spelling p k) (a : Iter p ν Φ n)
      (arms : Fin k → Iter p ν Φ (n + 1)) : Iter p ν Φ n
  | iter {n : Nat} (a : Iter p ν Φ n) (b : Iter p ν Φ (n + 1)) : Iter p ν Φ n

namespace Expr

open LambdaSSA (Tm)

/-- Keep the payload at zero while stepping over a right-branch temporary. -/
def dispatch : {k : Nat} → Tm Φ → (Fin k → Tm Φ) → Tm Φ
  | 0, a, _ => .abort a
  | 1, a, b => .let₁ a (b 0)
  | 2, a, b => .case a (b 0) (b 1)
  | _ + 3, a, b => .case a (b 0)
      (dispatch (.var 0) (fun j => (b j.succ).rename (DeBruijn.lift Nat.succ)))

def project (i : Fin k) (a : Tm Φ) : Tm Φ :=
  field (fun t => .let₂ t (.var 1)) (fun t => .let₂ t (.var 0)) i a

def expand : Expr p Φ → Tm Φ
  | .var i => .var i
  | .op f a => .op f a.expand
  | .let₁ a b => .let₁ a.expand b.expand
  | .tuple _ a => fold .unit .pair (fun j => (a j).expand)
  | .get _ i a => project i a.expand
  | .split _ a b => .let₂ a.expand b.expand
  | .inj _ i a => tag .inl .inr i a.expand
  | .matchSum _ a b => dispatch a.expand (fun j => (b j).expand)

def quote (p : Profile) : Tm Φ → Expr p Φ
  | .var i => .var i
  | .op f a => .op f (quote p a)
  | .let₁ a b => .let₁ (quote p a) (quote p b)
  | .unit => .tuple p.nil Fin.elim0
  | .pair a b => .tuple p.pair (Fin.cases (quote p a) (fun _ => quote p b))
  | .let₂ a b => .split p.pair (quote p a) (quote p b)
  | .inl a => .inj p.pair 0 (quote p a)
  | .inr a => .inj p.pair 1 (quote p a)
  | .case a l r => .matchSum p.pair (quote p a) (Fin.cases (quote p l) (fun _ => quote p r))
  | .abort a => .matchSum p.nil (quote p a) Fin.elim0

end Expr

namespace Region

/-- With no arms, abort into a private label, even when there are no external exits.
The private block is unreachable. -/
def dispatch : {k : Nat} → LambdaSSA.Tm Φ → (Fin k → LambdaSSA.Region Φ) → LambdaSSA.Region Φ
  | 0, a, _ => .cfg (.br 0 (.abort a)) 1 (fun _ => .br 0 .unit)
  | 1, a, b => .let₁ a (b 0)
  | 2, a, b => .case a (b 0) (b 1)
  | _ + 3, a, b => .case a (b 0)
      (dispatch (.var 0) (fun j => (b j.succ).renameVars (DeBruijn.lift Nat.succ)))

def expand : Region p Φ → LambdaSSA.Region Φ
  | .br l a => .br l a.expand
  | .let₁ a b => .let₁ a.expand b.expand
  | .split _ a b => .let₂ a.expand b.expand
  | .matchSum _ a b => dispatch a.expand (fun j => (b j).expand)
  | .cfg e k b => .cfg e.expand k (fun j => (b j).expand)

def quote (p : Profile) : LambdaSSA.Region Φ → Region p Φ
  | .br l a => .br l (Expr.quote p a)
  | .let₁ a b => .let₁ (Expr.quote p a) (quote p b)
  | .let₂ a b => .split p.pair (Expr.quote p a) (quote p b)
  | .case a l r => .matchSum p.pair (Expr.quote p a)
      (Fin.cases (quote p l) (fun _ => quote p r))
  | .cfg e k b => .cfg (quote p e) k (fun j => quote p (b j))

end Region

namespace Iter

open LetIter.LocallyNameless (Tm)

/-- Compact counterpart of Isotope's empty-terminated exit dispatcher. -/
def dispatch : {k n : Nat} → Tm ν Φ n → (Fin k → Tm ν Φ (n + 1)) → Tm ν Φ n
  | 0, _, a, _ => .abort a
  | 1, _, a, b => .let₁ a (b 0)
  | 2, _, a, b => .case a (b 0) (b 1)
  | _ + 3, _, a, b => .case a (b 0)
      (dispatch (.bv 0) (fun j => (b j.succ).underBinder))

def project (i : Fin k) (a : Tm ν Φ n) : Tm ν Φ n :=
  field (fun t => .let₂ t (.bv 1)) (fun t => .let₂ t (.bv 0)) i a

def expand : {n : Nat} → Iter p ν Φ n → Tm ν Φ n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => .op f a.expand
  | _, .let₁ a b => .let₁ a.expand b.expand
  | _, .tuple _ a => fold .unit .pair (fun j => (a j).expand)
  | _, .get _ i a => project i a.expand
  | _, .split _ a b => .let₂ a.expand b.expand
  | _, .inj _ i a => tag .inl .inr i a.expand
  | _, .matchSum _ a b => dispatch a.expand (fun j => (b j).expand)
  | _, .iter a b => .iter a.expand b.expand

def quote (p : Profile) : {n : Nat} → Tm ν Φ n → Iter p ν Φ n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => .op f (quote p a)
  | _, .let₁ a b => .let₁ (quote p a) (quote p b)
  | _, .unit => .tuple p.nil Fin.elim0
  | _, .pair a b => .tuple p.pair (Fin.cases (quote p a) (fun _ => quote p b))
  | _, .let₂ a b => .split p.pair (quote p a) (quote p b)
  | _, .inl a => .inj p.pair 0 (quote p a)
  | _, .inr a => .inj p.pair 1 (quote p a)
  | _, .case a l r => .matchSum p.pair (quote p a) (Fin.cases (quote p l) (fun _ => quote p r))
  | _, .abort a => .matchSum p.nil (quote p a) Fin.elim0
  | _, .iter a b => .iter (quote p a) (quote p b)

end Iter

end Silmaril.SSA.IndexedLambdaSSA
