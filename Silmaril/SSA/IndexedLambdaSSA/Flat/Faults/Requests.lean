module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Native
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Requests
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Backwards

/-! # Finite machine prefixes ending at a primitive request -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat

open Silmaril.Isotope Flat.Infinite Flat.Faults
open LambdaSSA.Semantics (Env)
open LambdaSSA.Resumption (TermCont)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s t m : σ} {f : Φ} {a : Value α} {r : LambdaSSA.Region Φ}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

namespace Faults

/-- Big-step faults coincide with a native machine prefix followed by
one failure witness. The pre-call and post-fault states can differ. -/
theorem fault_requests_iff :
    LambdaSSA.Semantics.Region.Fault instr faults env r s t ↔
      ∃ f a m, Requests instr env r s f a m ∧ faults f a m t :=
  ⟨Proofs.SSA.IndexedLambdaSSA.Flat.Faults.fault_requests, fun ⟨_, _, _, run, fail⟩ =>
    Proofs.SSA.IndexedLambdaSSA.Flat.Faults.request_fault run fail⟩

/-- A singleton test recovers the native offer without requiring a
response or a fault in the actual machine. -/
theorem requests_iff_probe :
    Requests instr env r s f a m ↔
      LambdaSSA.Semantics.Region.Fault instr (fun op arg st _ => op = f ∧ arg = a ∧ st = m)
        env r s m := by
  rw [fault_requests_iff]
  exact ⟨fun run => ⟨_, _, _, run, rfl, rfl, rfl⟩, fun ⟨_, _, _, run, rfl, rfl, rfl⟩ => run⟩

theorem request_step_iff (k : TermCont α Φ) :
    (∃ next t, LambdaSSA.Resumption.Step instr (.request f a k) m next t) ↔ ∃ v t, instr f a m v t :=
  ⟨fun ⟨_, t, step⟩ => let ⟨v, _, call⟩ := step.from_request; ⟨v, t, call⟩,
    fun ⟨v, t, call⟩ => ⟨.value v k, t, .instruction call⟩⟩

end Faults

namespace Infinite.Padding

/-- Both directions keep the requested operation, its argument and
the entire machine state immediately before the response. -/
theorem requests_iff (d : Padding g h) :
    Requests instr env h.erase s f a m ↔ Invokes instr env g s f a m :=
  requests_iff_probe.trans d.fault_iff

/-- The native request has no step and no alternative primitive outcome
at this state. Other nondeterministic prefixes may still make progress. -/
theorem blocked_iff (d : Padding g h) :
    (Requests instr env h.erase s f a m ∧ Blocked instr faults prim f a m) ↔
      Invokes instr env g s f a m ∧ Blocked instr faults prim f a m :=
  and_congr d.requests_iff Iff.rfl

/-- Any model of abortive exceptions can be tested separately, retaining
the failing call, input and post-exception state. -/
theorem fault_invokes_iff (d : Padding g h) :
    LambdaSSA.Semantics.Region.Fault instr faults env h.erase s t ↔
      ∃ f a m, Invokes instr env g s f a m ∧ faults f a m t := by
  simp only [fault_requests_iff, d.requests_iff]

end Infinite.Padding
end Silmaril.SSA.IndexedLambdaSSA.Flat
