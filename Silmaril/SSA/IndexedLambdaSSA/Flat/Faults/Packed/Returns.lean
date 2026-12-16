module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Paths
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Returns

/-! # Exits of the literal packed CFG with arbitrary captures -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat

open Silmaril.Isotope Flat.Infinite Flat.Faults
open LambdaSSA.Semantics (Env)
open LambdaSSA.FiniteCFG (packedExecutionRegion)
open LambdaSSA.Region (packedExitValue)
open LambdaSSA.Resumption (Run startRegion doneRegion region_adequacy)

universe u v w z
variable {Φ : Type v} {α : Type w} {σ : Type z} {b B e n j : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env : Env α} {s t : σ} {a : Value α}

/-- A finite native exit comes from a reachable point and a last jump. -/
theorem Faults.cfg_eval_iff {r : LambdaSSA.Region Φ} {rs : Fin b → LambdaSSA.Region Φ} :
    LambdaSSA.Semantics.Region.Eval instr env (.cfg r b rs) s j a t ↔
      ∃ x, Reach (Next instr env r rs s) x ∧ JumpAt instr env r rs s x (b + j) a t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.cfg_eval_iff

namespace Infinite.Padding

variable {τ : Type u} [TypeFormers τ] [HasTy Φ τ] {p : Profile}
  {R : Fin B → τ} {D : Fin e → τ} {β : BoundCtx τ n}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

/-- All packed returns have a well-formed tag in the original exit
range and use the single external offset zero. -/
theorem packed_eval_iff (d : Padding g h) (typed : h.HasType β R D) :
    LambdaSSA.Semantics.Region.Eval instr env (packedExecutionRegion typed) s j a t ↔
      ∃ i v, FiniteCFG.Eval instr env g s i v t ∧ j = 0 ∧ a = packedExitValue i.val v :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.eval_iff d typed

theorem packed_exit_at_iff (d : Padding g h) (typed : h.HasType β R D) (i : Fin e) :
    Run instr (startRegion env (packedExecutionRegion typed)) s (doneRegion 0 (packedExitValue i.val a)) t ↔
      FiniteCFG.Eval instr env g s i a t :=
  region_adequacy.trans (Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.eval_at d typed i)

/-- Normal and exceptional exits may share a payload type. Classify
by the original exit tag, including when the surface label is zero. -/
theorem packed_classified_exit_iff (d : Padding g h) (typed : h.HasType β R D)
    (accept : Fin e → Value α → σ → Prop) :
    (∃ i : Fin e, Run instr (startRegion env (packedExecutionRegion typed)) s
      (doneRegion 0 (packedExitValue i.val a)) t ∧ accept i a t) ↔
      ∃ i, FiniteCFG.Eval instr env g s i a t ∧ accept i a t := by
  simp only [d.packed_exit_at_iff typed]

end Infinite.Padding
end Silmaril.SSA.IndexedLambdaSSA.Flat
