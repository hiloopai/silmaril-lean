module

public import Silmaril.SSA.IndexedLambdaSSA.Typing.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Substitution.Defs

/-!
# Structural operations on the raw presentations

Simultaneous substitution and renaming act on free value indices in λSSA and
on bound indices in LetIter. They preserve arities, spellings and labels.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w
variable {p : Profile} {Φ : Type u} {ν : Type v} {Ψ : Type w} {n m : Nat}

namespace Expr

def rename (ρ : Nat → Nat) : Expr p Φ → Expr p Φ
  | .var i => .var (ρ i)
  | .op f a => .op f (a.rename ρ)
  | .tuple h a => .tuple h (fun i => (a i).rename ρ)
  | .get h i a => .get h i (a.rename ρ)
  | .inj h i a => .inj h i (a.rename ρ)
  | .let₁ a b => .let₁ (a.rename ρ) (b.rename (DeBruijn.lift ρ))
  | .split h a b => .split h (a.rename ρ) (b.rename (DeBruijn.lift (DeBruijn.lift ρ)))
  | .matchSum h a b => .matchSum h (a.rename ρ) (fun j => (b j).rename (DeBruijn.lift ρ))

def up (σ : Nat → Expr p Φ) : Nat → Expr p Φ
  | 0 => .var 0
  | i + 1 => (σ i).rename Nat.succ

def subst (σ : Nat → Expr p Φ) : Expr p Φ → Expr p Φ
  | .var i => σ i
  | .op f a => .op f (a.subst σ)
  | .tuple h a => .tuple h (fun i => (a i).subst σ)
  | .get h i a => .get h i (a.subst σ)
  | .inj h i a => .inj h i (a.subst σ)
  | .let₁ a b => .let₁ (a.subst σ) (b.subst (up σ))
  | .split h a b => .split h (a.subst σ) (b.subst (up (up σ)))
  | .matchSum h a b => .matchSum h (a.subst σ) (fun j => (b j).subst (up σ))

def mapInstr (g : Φ → Ψ) : Expr p Φ → Expr p Ψ
  | .var i => .var i
  | .op f a => .op (g f) (a.mapInstr g)
  | .tuple h a => .tuple h (fun i => (a i).mapInstr g)
  | .get h i a => .get h i (a.mapInstr g)
  | .inj h i a => .inj h i (a.mapInstr g)
  | .let₁ a b => .let₁ (a.mapInstr g) (b.mapInstr g)
  | .split h a b => .split h (a.mapInstr g) (b.mapInstr g)
  | .matchSum h a b => .matchSum h (a.mapInstr g) (fun j => (b j).mapInstr g)

end Expr

namespace Region

def rename (ρ : Nat → Nat) : Region p Φ → Region p Φ
  | .br l a => .br l (a.rename ρ)
  | .let₁ a b => .let₁ (a.rename ρ) (b.rename (DeBruijn.lift ρ))
  | .split h a b => .split h (a.rename ρ) (b.rename (DeBruijn.lift (DeBruijn.lift ρ)))
  | .matchSum h a b => .matchSum h (a.rename ρ) (fun j => (b j).rename (DeBruijn.lift ρ))
  | .cfg e k b => .cfg (e.rename ρ) k (fun j => (b j).rename (DeBruijn.lift ρ))

def subst (σ : Nat → Expr p Φ) : Region p Φ → Region p Φ
  | .br l a => .br l (a.subst σ)
  | .let₁ a b => .let₁ (a.subst σ) (b.subst (Expr.up σ))
  | .split h a b => .split h (a.subst σ) (b.subst (Expr.up (Expr.up σ)))
  | .matchSum h a b => .matchSum h (a.subst σ) (fun j => (b j).subst (Expr.up σ))
  | .cfg e k b => .cfg (e.subst σ) k (fun j => (b j).subst (Expr.up σ))

def mapInstr (g : Φ → Ψ) : Region p Φ → Region p Ψ
  | .br l a => .br l (a.mapInstr g)
  | .let₁ a b => .let₁ (a.mapInstr g) (b.mapInstr g)
  | .split h a b => .split h (a.mapInstr g) (b.mapInstr g)
  | .matchSum h a b => .matchSum h (a.mapInstr g) (fun j => (b j).mapInstr g)
  | .cfg e k b => .cfg (e.mapInstr g) k (fun j => (b j).mapInstr g)

end Region

namespace Iter

open LetIter.LocallyNameless (Tm)

def rename {n m : Nat} (ρ : Fin n → Fin m) : Iter p ν Φ n → Iter p ν Φ m
  | .fv x => .fv x
  | .bv i => .bv (ρ i)
  | .op f a => .op f (a.rename ρ)
  | .tuple h a => .tuple h (fun i => (a i).rename ρ)
  | .get h i a => .get h i (a.rename ρ)
  | .inj h i a => .inj h i (a.rename ρ)
  | .let₁ a b => .let₁ (a.rename ρ) (b.rename (Tm.up ρ))
  | .split h a b => .split h (a.rename ρ) (b.rename (Tm.up (Tm.up ρ)))
  | .matchSum h a b => .matchSum h (a.rename ρ) (fun j => (b j).rename (Tm.up ρ))
  | .iter a b => .iter (a.rename ρ) (b.rename (Tm.up ρ))

def up (σ : Fin n → Iter p ν Φ m) : Fin (n + 1) → Iter p ν Φ (m + 1) :=
  Fin.cases (.bv 0) (fun i => (σ i).rename Fin.succ)

def subst {n m : Nat} (σ : Fin n → Iter p ν Φ m) : Iter p ν Φ n → Iter p ν Φ m
  | .fv x => .fv x
  | .bv i => σ i
  | .op f a => .op f (a.subst σ)
  | .tuple h a => .tuple h (fun i => (a i).subst σ)
  | .get h i a => .get h i (a.subst σ)
  | .inj h i a => .inj h i (a.subst σ)
  | .let₁ a b => .let₁ (a.subst σ) (b.subst (up σ))
  | .split h a b => .split h (a.subst σ) (b.subst (up (up σ)))
  | .matchSum h a b => .matchSum h (a.subst σ) (fun j => (b j).subst (up σ))
  | .iter a b => .iter (a.subst σ) (b.subst (up σ))

def mapInstr {n : Nat} (g : Φ → Ψ) : Iter p ν Φ n → Iter p ν Ψ n
  | .fv x => .fv x
  | .bv i => .bv i
  | .op f a => .op (g f) (a.mapInstr g)
  | .tuple h a => .tuple h (fun i => (a i).mapInstr g)
  | .get h i a => .get h i (a.mapInstr g)
  | .inj h i a => .inj h i (a.mapInstr g)
  | .let₁ a b => .let₁ (a.mapInstr g) (b.mapInstr g)
  | .split h a b => .split h (a.mapInstr g) (b.mapInstr g)
  | .matchSum h a b => .matchSum h (a.mapInstr g) (fun j => (b j).mapInstr g)
  | .iter a b => .iter (a.mapInstr g) (b.mapInstr g)

end Iter

/-- Native label substitution followed by quotation. This operation normalizes spellings. -/
def Region.lsubst (σ : Nat → Region p Φ) (r : Region p Φ) : Region p Φ :=
  Region.quote p (r.expand.lsubst (fun i => (σ i).expand))

/-- Free-name substitution into LetIter, with normalization. -/
def Iter.fsubst [DecidableEq ν] (x : ν) (s a : Iter p ν Φ n) : Iter p ν Φ n :=
  Iter.quote p (LetIter.LocallyNameless.Tm.fsubst x s.expand a.expand)

variable {τ : Type*} [TypeFormers τ] [HasTy Φ τ]

def Expr.TypedSub (Γ Δ : List τ) (σ : Nat → Expr p Φ) : Prop :=
  ∀ ⦃i A⦄, Γ[i]? = some A → Expr.Typed Δ (σ i) A

def Iter.TypedSub [DecidableEq ν] (Γ : Ctx ν τ) (β : BoundCtx τ n) (δ : BoundCtx τ m)
    (σ : Fin n → Iter p ν Φ m) : Prop :=
  ∀ i, Iter.Typed Γ δ (σ i) (β.get i)

end Silmaril.SSA.IndexedLambdaSSA
