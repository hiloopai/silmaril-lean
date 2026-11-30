module

public import Silmaril.Semantics.Rust.RustBelt.Operational.Iris.Defs
public import Iris.ProgramLogic.Adequacy
import Silmaril.Semantics.Rust.RustBelt.Operational.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Operational

open Silmaril.Semantics.Rust.RustBelt.Operational
open Iris.ProgramLogic

private theorem erased_step_iff {start finish : Config} :
    Language.ErasedStep start finish ↔ PoolStep start finish := by
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | atomic h before after => exact .schedule h.2
  · intro h
    cases h with
    | schedule h => exact ⟨[], .atomic (And.intro rfl h) _ _⟩

theorem iris_reaches_iff {start finish : Config} :
    FromMathlib.Relation.ReflTransGen Language.ErasedStep start finish ↔ Reaches start finish := by
  constructor
  · intro h
    induction h using FromMathlib.Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head hs _ ih => exact .step (erased_step_iff.mp hs) ih
  · intro h
    induction h with
    | refl => exact .refl
    | step hs _ ih => exact ih.head (erased_step_iff.mpr hs)

theorem adequate_nonracing {e : Expr} {heap : Heap} {post : Literal → Heap → Prop}
    (adequate : Iris.ProgramLogic.adequate .NotStuck e heap post)
    {reached : Config} (reach : Reaches ([e], heap) reached) :
    NonracingThreadpool reached.1 reached.2 := by
  apply safe_reachable_nonracing ?_ reach
  intro cfg path thread mem
  have h := adequate.adequate_not_stuck cfg.1 cfg.2 thread rfl (iris_reaches_iff.mpr path) mem
  rcases h with h | ⟨_, next, heap', children, h⟩
  · exact .inl h
  · exact .inr ⟨next, heap', children, h.2⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.Operational
