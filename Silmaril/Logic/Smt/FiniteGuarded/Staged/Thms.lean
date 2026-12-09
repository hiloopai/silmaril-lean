module

public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs
import Silmaril.Proofs.Logic.Smt.FiniteGuarded.Staged.Correctness

@[expose] public section

namespace Silmaril.Logic.Smt.FiniteGuarded.Staged

variable {Γ : List (String × Ty)} {ρ : Model} {n : Nat} {ks : List (Fin n)} {input : TermMatrix n}

/-- The encoder accepts exactly when the combined names are pairwise distinct. -/
theorem compile_iff (Γ : List (String × Ty)) (ks : List (Fin n)) (input : TermMatrix n) (names : Names n) :
    (compile Γ ks input names).isSome = true ↔ Fresh Γ names ks.length :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.compile_iff Γ ks input names

/-- One Boolean declaration and one equation per cell and stage, including
the input stage. Each non-input equation uses only preceding-stage names. -/
theorem sizes (b : Block Γ ks input) :
    b.decls.length = Γ.length + (ks.length + 1) * (n * n) ∧
    b.asserts.length = (ks.length + 1) * (n * n) :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.sizes b

/-- Every stage variable is forced to the Boolean closure through its prefix
of pivots, not merely to a post-fixed point. -/
theorem projects (b : Block Γ ks input) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) (h : b.Holds ρ) :
    ∀ j ≤ ks.length, Evaluates b.decls ρ (cells b.names j) (boolStages (ks.take j) v) :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.projects b hi h

/-- A satisfying stage model projects to the existing bounded Boolean closure.
For `warshall`, the pivot list is the one used by `boolWarshall`. -/
theorem output_eval (b : Block Γ ks input) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) (h : b.Holds ρ) :
    Evaluates b.decls ρ b.output (boolStages ks v) :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.output_eval b hi h

/-- Replacing the expanded expression by its staged output preserves its actual SMT evaluation. -/
theorem projected_eval (b : Block Γ ks input) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) (h : b.Holds ρ)
    (a c : Fin n) : (b.output a c).eval b.decls ρ = (stages ks input a c).eval Γ ρ :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.projected_eval b hi h a c

/-- The canonical extension leaves every original declaration value unchanged. -/
theorem extend_agrees (b : Block Γ ks input) (ρ : Model) (v : BoolMatrix n) : Agrees Γ ρ (b.extend ρ v) :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.extend_agrees b ρ v

/-- Every well-sorted original model with Boolean input cells extends to a
well-sorted model of all stage equations. -/
theorem extend_holds (b : Block Γ ks input) (hs : Sorted Γ ρ) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) :
    b.Holds (b.extend ρ v) :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.extend_holds b hs hi

/-- Any successful evaluation of an original term survives the canonical extension,
including the original assertions of an enclosing script. -/
theorem eval_extend (b : Block Γ ks input) (v : BoolMatrix n) {t : Term} {x : Val} (h : t.eval Γ ρ = some x) :
    t.eval b.decls (b.extend ρ v) = some x :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.eval_extend b v h

/-- A successful original evaluation survives appending declarations under
any model agreeing on the original declarations. -/
theorem eval_append {Δ : List (String × Ty)} {τ : Model} (h : Agrees Γ ρ τ) {t : Term} {v : Val}
    (he : t.eval Γ ρ = some v) : t.eval (Γ ++ Δ) τ = some v :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.eval_append h he

/-- Stage equations are Boolean in a sorted model with Boolean inputs, even
when false. Useful for transporting truth back from a larger context. -/
theorem assertions_boolean (b : Block Γ ks input) (hs : Sorted b.decls ρ) {v : BoolMatrix n}
    (hi : Evaluates Γ ρ input v) (t : Term) (ht : t ∈ b.asserts) :
    ∃ flag : Bool, t.eval b.decls ρ = some (.bool flag) :=
  Proofs.Logic.Smt.FiniteGuarded.Staged.assertions_boolean b hs hi t ht

end Silmaril.Logic.Smt.FiniteGuarded.Staged
