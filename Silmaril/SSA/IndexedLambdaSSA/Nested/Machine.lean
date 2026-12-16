module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Execution
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Machine
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Reflection

/-! # Infinite small-step adequacy in both directions -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope LambdaSSA.Resumption
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile}
  {I : Φ → Value α → σ → Value α → σ → Prop}
  {a b : Control α Φ} {s t : σ} {env : Env α}

theorem Forever.unfold (h : Forever I a s) : ∃ b t, Step I a s b t ∧ Forever I b t :=
  Proofs.SSA.IndexedLambdaSSA.Nested.unfold_run h

theorem Forever.prepend (h : Forever I b t) (prefixRun : Run I a s b t) : Forever I a s :=
  Proofs.SSA.IndexedLambdaSSA.Nested.prepend_run prefixRun h

/-- Internal divergence means one actual infinite machine execution.
The instruction relation need not be deterministic or total. -/
theorem native_forever_iff {r : LambdaSSA.Region Φ} :
    LambdaSSA.Semantics.Diverges I (.region env r s) ↔ Forever I (startRegion env r) s :=
  ⟨Proofs.SSA.IndexedLambdaSSA.Nested.to_machine, Proofs.SSA.IndexedLambdaSSA.Nested.from_machine⟩

theorem forever_iff {F : Φ → Value α → σ → σ → Prop} {r : Region p Φ} :
    ((runs I F (fun _ _ _ => False)).region env r).diverges s ↔ Forever I (startRegion env r.expand) s :=
  internal_iff.trans native_forever_iff

end Silmaril.SSA.IndexedLambdaSSA.Nested
