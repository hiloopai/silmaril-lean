module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Returns
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Graph

/-!
# Infinite execution across a lexical CFG boundary

Complements `Flat.Faults.cfg_eval_iff` and `cfg_fault_iff` for arbitrary
native entries and blocks. Each visited block sees the saved environment.
-/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope Flat.Infinite Flat.Faults
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.External (Diverges)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {b : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s : σ} {e : LambdaSSA.Region Φ} {rows : Fin b → LambdaSSA.Region Φ}

/-- Either infinitely many transfers complete here, or after finitely many
transfers the execution stays in a divergent child (possibly the entry). -/
theorem cfg_diverges_iff :
    Diverges instr prim (.region env (.cfg e b rows) s) ↔
      (∃ path, IsPath (Next instr env e rows s) path) ∨
      (∃ x, Reach (Next instr env e rows s) x ∧
        At env e rows s (fun ρ r t => Diverges instr prim (.region ρ r t)) x) :=
  Proofs.SSA.IndexedLambdaSSA.Nested.cfg_diverges_iff

end Silmaril.SSA.IndexedLambdaSSA.Nested
