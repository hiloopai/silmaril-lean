module

public import Silmaril.Computability.Pds.Stage.Defs

/-!
# Finite-stack wiring: running a machine inside a machine with more stacks

A machine built from verified kernels over one stack family `K` often needs a few stacks of
another alphabet next to them — the [grammar](../Grammar/Defs.lean)'s bit and counter stacks
next to record stacks of `Store.WSym`, say. This module is the wiring for that, stated once for
arbitrary machines:

* `extAlph Γ Δ` is the alphabet family of the stacks `K ⊕ J`: the old stacks keep their
  alphabets, the new ones get `Δ`;
* `extStk S E` puts the old stack contents `S` and the new ones `E` side by side;
* `extStmt q` runs the statement `q` on the old stacks of the extended family, untouched
  otherwise: labels, state and every push, peek and pop are the same;
* `relabel g q` renames the labels a statement jumps to, so a program written over one label
  type can be placed inside a larger one.

[The header](Thms.lean) proves that this is **transition-preserving**: one step of the extended
machine at a label where it agrees with `extStmt` of the original is that step, with the new
stacks unchanged; exact-step runs carry over to the extended machine with their step counts,
both runs that end at a label the larger machine handles itself and runs that halt. No
relabelled alphabet is assumed equal to another; the new stacks are a separate summand.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Wire

open Turing

variable {K J : Type} {Γ : K → Type} {Δ : J → Type} {Λ Λ' σ : Type}

/-- The alphabets of the extended stack family: the old stacks keep theirs, the new stacks
read `Δ`. -/
@[reducible] def extAlph (Γ : K → Type) (Δ : J → Type) : K ⊕ J → Type
  | .inl k => Γ k
  | .inr j => Δ j

/-- Old stack contents and new ones, side by side. -/
def extStk (S : ∀ k, List (Γ k)) (E : ∀ j, List (Δ j)) : ∀ x, List (extAlph Γ Δ x)
  | .inl k => S k
  | .inr j => E j

/-- A statement over the old stacks, run on the old summand of the extended family. -/
def extStmt (Δ : J → Type) : TM2.Stmt Γ Λ σ → TM2.Stmt (extAlph Γ Δ) Λ σ
  | .push k f q => .push (.inl k) f (extStmt Δ q)
  | .peek k f q => .peek (.inl k) f (extStmt Δ q)
  | .pop k f q => .pop (.inl k) f (extStmt Δ q)
  | .load a q => .load a (extStmt Δ q)
  | .branch p q₁ q₂ => .branch p (extStmt Δ q₁) (extStmt Δ q₂)
  | .goto l => .goto l
  | .halt => .halt

/-- A configuration over the old stacks, with the new stacks holding `E`. -/
def extCfg (E : ∀ j, List (Δ j)) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (extAlph Γ Δ) Λ σ :=
  ⟨c.l, c.var, extStk c.stk E⟩

/-- Rename the labels a statement jumps to. -/
def relabel (g : Λ → Λ') : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ' σ
  | .push k f q => .push k f (relabel g q)
  | .peek k f q => .peek k f (relabel g q)
  | .pop k f q => .pop k f (relabel g q)
  | .load a q => .load a (relabel g q)
  | .branch p q₁ q₂ => .branch p (relabel g q₁) (relabel g q₂)
  | .goto l => .goto fun s => g (l s)
  | .halt => .halt

/-- **The embedding hypothesis**: at every label `P` marks, the extended machine `M'` runs the
original machine's statement on the old stacks. Elsewhere `M'` is free. -/
def Embeds (P : Λ → Prop) (M : Λ → TM2.Stmt Γ Λ σ)
    (M' : Λ → TM2.Stmt (extAlph Γ Δ) Λ σ) : Prop :=
  ∀ l, P l → M' l = extStmt Δ (M l)

end Silmaril.Computability.Pds.Wire

end
