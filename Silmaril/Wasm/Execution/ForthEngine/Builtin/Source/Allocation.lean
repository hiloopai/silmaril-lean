module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Allocation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Source.Allocation

/-! # Allocation policies for a single imported word -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source

open Core Numerics

variable {P : Profile} {ma : Nat} {mi : MemInst} {out : Option MemInst} {b : Bounds}
  {ws : Words.Table} {ready : Bool} {q : Machine.State} {id i : Cell} {permit : Nat → Bool}
  {o : GrowKind → Nat → Nat → Nat → Bool}

/-- A checked increase cannot wrap the slot index. -/
theorem requested_lt (hb : b.valid) (h : requested b ws ready q id = some i) : i < maxSlots :=
  Proofs.requested_lt hb h

/-- Policies that agree on the one requested slot give identical preflight results. -/
theorem preflight_eq (hb : b.valid)
    (h : out.isSome = Step.accepted mi.pages permit (requested b ws ready q id)) :
    Machine.preflight b (env ws ready mi out) q id =
      Machine.preflight b { arity := arity ws ready, need := Machine.space mi.pages permit } q id :=
  Proofs.preflight_eq hb h

theorem dispatch_eq (hb : b.valid)
    (h : out.isSome = Step.accepted mi.pages permit (requested b ws ready q id)) :
    Machine.dispatch b (env ws ready mi out) q .builtin id =
      Machine.dispatch b { arity := arity ws ready, need := Machine.space mi.pages permit }
        q .builtin id := by
  simp only [Machine.dispatch, preflight_eq hb h]

/-- The provider world contains a real memory whenever preflight reaches the call. -/
theorem request_accepted {req : Machine.Request} (hb : b.valid)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) out)
    (pre : Machine.preflight b (env ws ready mi out) q id = .ok req) :
    out.isSome = true :=
  Proofs.request_accepted hb reserve pre

/-- Select a physical outcome for this step from an admissible policy. -/
theorem reserve_of_allocator (hb : b.valid) (alloc : Step.Allocator P ma mi permit) :
    ∃ out, Step.Reserve P ma mi (requested b ws ready q id) out ∧
      out.isSome = Step.accepted mi.pages permit (requested b ws ready q id) :=
  Proofs.reserve_of_allocator hb alloc

/-- Every physical outcome can be observed by a full allocator at the current memory. -/
theorem allocator_of_reserve (hb : b.valid) (mem32 : mi.type.address = .i32)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) out) :
    ∃ permit, Step.Allocator P ma mi permit ∧
      out.isSome = Step.accepted mi.pages permit (requested b ws ready q id) :=
  Proofs.allocator_of_reserve hb mem32 reserve

/-- For a deterministic oracle the policy agrees with every physical outcome. -/
theorem reserve_matches (hb : b.valid) (alloc : Step.Allocator (.deterministic o) ma mi permit)
    (reserve : Step.Reserve (.deterministic o) ma mi (requested b ws ready q id) out) :
    out.isSome = Step.accepted mi.pages permit (requested b ws ready q id) :=
  Proofs.reserve_matches hb alloc reserve

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source
