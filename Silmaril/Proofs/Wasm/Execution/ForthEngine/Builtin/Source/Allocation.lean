module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Allocation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Source.Preflight
import Silmaril.Wasm.Execution.ForthEngine.Machine.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms

/-! Relate an individual physical reservation to a machine allocation policy. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs

open Core Numerics

variable {P : Profile} {ma : Nat} {mi : MemInst} {out : Option MemInst} {b : Bounds}
  {ws : Words.Table} {ready : Bool} {q : Machine.State} {id i : Cell} {permit : Nat → Bool}
  {o : GrowKind → Nat → Nat → Nat → Bool}

theorem requested_lt (hb : b.valid) (h : requested b ws ready q id = some i) : i < maxSlots := by
  unfold requested at h
  split at h
  · cases h
  · rename_i req pre
    obtain ⟨_, _, data, cap⟩ := Machine.preflight_ok pre
    have size := congrArg List.length data
    simp only [List.length_append, List.length_reverse] at size
    unfold need at h
    split at h
    · rename_i inc
      change req.args.length < req.outputs at inc
      cases h
      change (BitVec.ofNat 32 (q.data.length - req.args.length + req.outputs - 1)).toNat < maxSlots.toNat
      have limit := hb.2.1
      change b.data.toNat ≤ maxSlots.toNat at limit
      have maxBound := maxSlots.isLt
      simp only [BitVec.toNat_ofNat]
      omega
    · cases h

theorem preflight_eq (hb : b.valid)
    (h : out.isSome = Step.accepted mi.pages permit (requested b ws ready q id)) :
    Machine.preflight b (env ws ready mi out) q id =
      Machine.preflight b { arity := arity ws ready, need := Machine.space mi.pages permit } q id := by
  cases ar : arity ws ready id with
  | none => simp [Machine.preflight, env, ar]
  | some sizes =>
    obtain ⟨p, n⟩ := sizes
    by_cases short : q.data.length < p
    · simp [Machine.preflight, env, ar, short]
    by_cases full : b.data.toNat < q.data.length - p + n
    · simp [Machine.preflight, env, ar, short, full]
    by_cases inc : p < n
    · let count := q.data.length - p + n
      let slot := BitVec.ofNat 32 (count - 1)
      have requested_eq : requested b ws ready q id = some slot := by
        simp [requested, Machine.preflight, ar, short, full, need,
          Nat.min_eq_left (Nat.le_of_not_gt short), inc, slot, count]
      have index : slot.toNat + 1 = count := by
        have limit := hb.2.1
        change b.data.toNat ≤ maxSlots.toNat at limit
        have maxBound := maxSlots.isLt
        simp only [slot, count, BitVec.toNat_ofNat]
        omega
      rw [requested_eq] at h
      change out.isSome = Machine.space mi.pages permit (slot.toNat + 1) at h
      rw [index] at h
      have same : Machine.space mi.pages (fun _ => out.isSome) count =
          Machine.space mi.pages permit count := by
        simp only [Machine.space] at h ⊢
        split <;> simp_all only [↓reduceIte]
      unfold count at same
      simp only [Machine.preflight, env, ar, same]
    · simp [Machine.preflight, env, ar, short, full, inc]

theorem request_accepted {req : Machine.Request} (hb : b.valid)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) out)
    (pre : Machine.preflight b (env ws ready mi out) q id = .ok req) :
    out.isSome = true := by
  obtain ⟨decision, hd, rfl⟩ := backward reserve
  have chosen := (forward hb hd).2
  simp only [Machine.dispatch, pre] at chosen
  cases decision with
  | stop _ => cases chosen
  | call _ _ => rfl

theorem reserve_of_allocator (hb : b.valid) (alloc : Step.Allocator P ma mi permit) :
    ∃ out, Step.Reserve P ma mi (requested b ws ready q id) out ∧
      out.isSome = Step.accepted mi.pages permit (requested b ws ready q id) := by
  cases h : requested b ws ready q id with
  | none => exact ⟨some mi, rfl, rfl⟩
  | some i => exact alloc i (requested_lt hb h)

theorem allocator_of_reserve (hb : b.valid) (mem32 : mi.type.address = .i32)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) out) :
    ∃ permit, Step.Allocator P ma mi permit ∧
      out.isSome = Step.accepted mi.pages permit (requested b ws ready q id) := by
  cases h : requested b ws ready q id <;> rw [h] at reserve
  · obtain ⟨permit, alloc⟩ := Step.allocator_exists P ma mem32
    exact ⟨permit, alloc, by rw [show out = some mi from reserve]; rfl⟩
  · exact Step.allocator_of_grant mem32 (requested_lt hb h) reserve

theorem reserve_matches (hb : b.valid) (alloc : Step.Allocator (.deterministic o) ma mi permit)
    (reserve : Step.Reserve (.deterministic o) ma mi (requested b ws ready q id) out) :
    out.isSome = Step.accepted mi.pages permit (requested b ws ready q id) := by
  cases h : requested b ws ready q id <;> rw [h] at reserve
  · rw [show out = some mi from reserve]; rfl
  · obtain ⟨next, grant, matched⟩ := alloc _ (requested_lt hb h)
    rw [← grant.unique reserve]
    exact matched

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs
