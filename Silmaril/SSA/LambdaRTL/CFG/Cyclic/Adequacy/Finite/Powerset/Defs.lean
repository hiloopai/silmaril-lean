module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep.Defs
public import Silmaril.Semantics.ElgotMonads.Defs

/-!
# Primitive transition rules for powerset models

A request relates its operands to a set of permitted replies. A path
chooses one reply per cursor until its first external transfer. There is
no monadic sequencing, iteration, or denotational evaluation in these
rules. Empty primitive relations block the corresponding transition.
-/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Powerset

open SmallStep

universe u
variable {V K F α R : Type u} [DecidableEq V]
  (m : Model F SetM α) (jump : Transfer V K α → R ⊕ Cursor V K F α)

/-- A reply in the primitive relation licenses its pure control action.
A transfer runs the table lookup. Every other action resumes locally. -/
def Move (c : Cursor V K F α) (out : R ⊕ Cursor V K F α) : Prop :=
  let q := request m c
  ∃ a ∈ q.ask.run, Sum.elim jump Sum.inr (q.next a) = out

inductive Runs : Cursor V K F α → R → Prop
  | stop {c r} : Move m jump c (.inl r) → Runs c r
  | more {c d r} : Move m jump c (.inr d) → Runs d r → Runs c r

variable [DecidableEq K]

def RunsRTL (g : CFG V K F) (σ : V → α) (π : Transfer V K α → R) (r : R) : Prop :=
  Runs m (resume (mutable g.blocks π)) (.exec (g.entry, σ)) r

def RunsSSA (g : CFG V K F) (ρ : V → α) (r : K × α) : Prop :=
  Runs m (resume (lexical g.blocks ρ)) (.exec (g.entry, ρ)) r

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Powerset
