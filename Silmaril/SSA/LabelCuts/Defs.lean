module

public import Silmaril.SSA.RecordDerivations.Defs
public import Silmaril.SSA.AssertionFlowcharts.Nested.Defs

/-! # Transitivity through stoup composition and recursion

New definitions for [Neel Krishnaswami's *ssa-v2*](../../../NOTICES/KrishnaswamiSSA/README.md),
base §4.11 and theory §1.9. The judgments are the original ones.
-/

@[expose] public section
namespace SSA.LabelCuts
open Ref SSA.Std BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}

/-- Both constructions install a handler for transfers from the body.
A loop also lets the body call itself. -/
inductive Form where
  | bind
  | loop

def Form.target : Form → sig.LTy → sig.LTy → sig.LTy
  | .bind, k, _ => k
  | .loop, k, j => .prod k j

def Form.ports (f : Form) (K : LTyR (model N) Γ k) (B : LTyR (model N) Γ j) :
    LTyR (model N) Γ (f.target k j) :=
  match f with
  | .bind => K
  | .loop => .prod K B

def Form.apply (f : Form) (t : RTm (model N) Γ l (.lab k))
    (r : RTm (model N) Γ (f.target k j) (.lab j)) : RTm (model N) Γ l (.lab j) :=
  match f with
  | .bind => .slet t r
  | .loop => .fix t r

/-- A transfer to the handler, excluding recursive re-entry. -/
def Form.reply (f : Form) (z : (model N).lab k) : (model N).lab (f.target k j) :=
  match f with
  | .bind => z
  | .loop => .inl z

/-- A finite nonempty chain of principal congruences. Each link chooses
its own handler interface. Both operands of every cut can use the witness.
`D` determines which handler proofs are available. Body proofs use every rule. -/
inductive Chain (f : Form) (D : Site.J N → Prop) (X : LTyR (model N) Γ l)
    (B : LTyR (model N) Γ j) :
    RTm (model N) Γ l (.lab k) → RTm (model N) Γ (f.target k j) (.lab j) →
    RTm (model N) Γ l (.lab k) → RTm (model N) Γ (f.target k j) (.lab j) → Prop where
  | link {t r u s K} : D (.eqLab X t u K) → Proven (.eqLab (f.ports K B) r s B) →
      Chain f D X B t r u s
  | trans {t r v q u s} : Chain f D X B t r v q → Chain f D X B v q u s →
      Chain f D X B t r u s

/-- The actual handler inputs of a pure body, before hiding any witness.
The heap is unchanged. Silent divergence contributes no handler input. -/
def Returns (f : Form) (B : LTyR (model N) Γ j) (r : RTm (model N) Γ (f.target k j) (.lab j))
    (γ : (model N).env Γ) (z : (model N).lab k) (w : Heap N) : Prop :=
  ∃ x, w ∈ B.at γ x ∧ r.den γ x = Tree.ret (f.reply (j := j) z)

end SSA.LabelCuts
