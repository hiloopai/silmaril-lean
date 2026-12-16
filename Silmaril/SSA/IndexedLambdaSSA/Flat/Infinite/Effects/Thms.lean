module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Effects.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.Effects

/-! # Event histories of infinite paths, including eventually silent paths -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)

universe u v w z
variable {Φ : Type u} {α : Type v} {σ : Type w} {ε : Type z} {p : Profile} {b B e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {emit : Φ → Value α → σ → Value α → σ → List ε}
  {env : Env α} {s : σ} {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

theorem transfer_project {x y : Point α (σ × List ε)}
    (step : Transfer (record instr emit) env g (s, []) x y) :
    Transfer instr env g s x.forget y.forget ∧ x.history <+: y.history :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.transfer_project step

/-- Histories grow by appending events in execution order. There is no
requirement that any transfer produce an event. -/
theorem history_prefix {trace : Nat → Point α (σ × List ε)}
    (hp : IsPath (Transfer (record instr emit) env g (s, [])) trace) {i j : Nat} (le : i ≤ j) :
    (trace i).history <+: (trace j).history := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (transfer_project (hp.2 _)).2

/-- Every path can be instrumented. Erasing the history of any such
execution recovers a path, including when no call emits anything. -/
theorem path_record_iff (emit : Φ → Value α → σ → Value α → σ → List ε) (path : Nat → Point α σ) :
    IsPath (Transfer instr env g s) path ↔
      ∃ trace, IsPath (Transfer (record instr emit) env g (s, [])) trace ∧
        Point.forget ∘ trace = path :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Infinite.path_record_iff emit path

/-- Every indexed path lifts to a logged native path and every such path
projects back. No determinism assumption is needed for either direction. -/
theorem Padding.record_iff (d : Padding g h)
    (emit : Φ → Value α → σ → Value α → σ → List ε) (path : Nat → Point α σ) :
    IsPath (Transfer instr env g s) path ↔
      ∃ trace, IsPath (NativeTransfer (record instr emit) env h (s, [])) trace ∧
        Point.forget ∘ trace = path := by
  simp only [d.path_iff]
  exact path_record_iff emit path

/-- At a fixed unlogged path, the sets of possible ordered histories are
equal. Thus unbounded, eventually constant and empty histories all transport. -/
theorem Padding.history_iff (d : Padding g h) (path : Nat → Point α σ) (logs : Nat → List ε) :
    (∃ trace, IsPath (NativeTransfer (record instr emit) env h (s, [])) trace ∧
      Point.forget ∘ trace = path ∧ Point.history ∘ trace = logs) ↔
    (∃ trace, IsPath (Transfer (record instr emit) env g (s, [])) trace ∧
      Point.forget ∘ trace = path ∧ Point.history ∘ trace = logs) :=
  d.observed_path_iff _

/-- Test the history at the instant of a primitive invocation, even in a
tree that never completes a jump. The predicate may specify the opcode,
argument, input state and accumulated history. Infinite transfers alone
do not satisfy this test. -/
theorem Padding.invocation_iff (d : Padding g h) (test : Φ → Value α → σ × List ε → Prop) :
    (∃ x, Reach (NativeTransfer (record instr emit) env h (s, [])) x ∧
      NativeLocal (record instr emit) test env h (s, []) x) ↔
    ReachesPrimitive (record instr emit) test env g (s, []) := by
  simp only [d.reached_primitive_iff, ReachesPrimitive]

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
