module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Defs

/-! Decoding each allocation observation in the independent list machine. -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs

open Core Numerics

variable {P : Profile} {ma : Nat} {mi next : MemInst} {b : Bounds}
  {ws : Words.Table} {ready : Bool} {q : Machine.State} {id : Cell}
  {d : Words.Descriptor} {decision : Decision}

def request (q : Machine.State) (id : Cell) (sig : Words.Signature) : Machine.Request :=
  ⟨id, (q.data.take sig.inputs).reverse, sig.outputs, q.data.drop sig.inputs⟩

def supply (mi : MemInst) : Decision → Option MemInst
  | .stop .allocation => none
  | .stop _ => some mi
  | .call _ next => some next

def action (q : Machine.State) (id : Cell) : Decision → Machine.Action
  | .stop status => .done (q, status)
  | .call d _ => .external (request q id d.sig)

theorem granted {word : Option Words.Descriptor} {n : Nat}
    (h : Preflight P ma mi b.data.toNat n word (.call d next)) :
    d.sig.inputs ≤ n ∧ n - d.sig.inputs + d.sig.outputs ≤ b.data.toNat ∧
      Step.Reserve P ma mi (need n d.sig) (some next) := by
  cases h with | granted inputs outputs grant => exact ⟨inputs, outputs, grant⟩

private theorem requested_some (find : lookup ws ready id = some d)
    (inputs : d.sig.inputs ≤ q.data.length)
    (outputs : q.data.length - d.sig.inputs + d.sig.outputs ≤ b.data.toNat) :
    requested b ws ready q id = need q.data.length d.sig := by
  simp [requested, Machine.preflight, arity, find, Nat.not_lt_of_le inputs,
    Nat.not_lt_of_le outputs, Nat.min_eq_left inputs]

private theorem refused {depth : Nat} {sig : Words.Signature} (hb : b.valid)
    (cap : depth - sig.inputs + sig.outputs ≤ b.data.toNat)
    (h : Step.Reserve P ma mi (need depth sig) none) :
    sig.inputs < sig.outputs ∧
      Machine.space mi.pages (fun _ => false) (depth - sig.inputs + sig.outputs) = false := by
  by_cases inc : sig.inputs < sig.outputs
  · simp only [need, inc, ↓reduceIte, Step.Reserve] at h
    cases h with
    | fail lt _ =>
      have hd := hb.2.1
      change b.data.toNat ≤ 268435455 at hd
      have index : (BitVec.ofNat 32 (depth - sig.inputs + sig.outputs - 1)).toNat + 1 =
          depth - sig.inputs + sig.outputs := by
        simp only [BitVec.toNat_ofNat]
        omega
      rw [Room.required, index] at lt
      exact ⟨inc, by simp [Machine.space, Memory.pagesFor, Nat.not_le_of_gt lt]⟩
  · simp [need, inc, Step.Reserve] at h

theorem forward (hb : b.valid)
    (h : Preflight P ma mi b.data.toNat q.data.length (lookup ws ready id) decision) :
    Step.Reserve P ma mi (requested b ws ready q id) (supply mi decision) ∧
      Machine.dispatch b (env ws ready mi (supply mi decision)) q .builtin id =
        action q id decision := by
  generalize find : lookup ws ready id = word at h
  cases h with
  | missing =>
    simp [requested, Machine.preflight, Machine.dispatch, env, arity, find, Step.Reserve, supply, action]
  | short h =>
    simp [requested, Machine.preflight, Machine.dispatch, env, arity, find, h, Step.Reserve, supply, action]
  | full inputs outputs =>
    simp [requested, Machine.preflight, Machine.dispatch, env, arity, find, Nat.not_lt_of_le inputs,
      outputs, Step.Reserve, supply, action]
  | refused inputs outputs r =>
    rw [requested_some find inputs outputs]
    obtain ⟨inc, no⟩ := refused hb outputs r
    refine ⟨r, ?_⟩
    simp [Machine.dispatch, Machine.preflight, env, arity, find, Nat.not_lt_of_le inputs,
      Nat.not_lt_of_le outputs, inc, no, supply, action]
  | @granted d next inputs outputs r =>
    rw [requested_some find inputs outputs]
    have bound := (Memory.pagesFor_le _).mpr (Nat.le_trans outputs hb.2.1)
    have yes : Machine.space mi.pages (fun _ => true)
        (q.data.length - d.sig.inputs + d.sig.outputs) = true := by
      simp [Machine.space, Nat.not_lt_of_le bound]
    refine ⟨r, ?_⟩
    simp [Machine.dispatch, Machine.preflight, env, arity, find, Nat.not_lt_of_le inputs,
      Nat.not_lt_of_le outputs, yes, supply, action, request]

theorem backward {out : Option MemInst} (h : Step.Reserve P ma mi (requested b ws ready q id) out) :
    ∃ decision, Preflight P ma mi b.data.toNat q.data.length (lookup ws ready id) decision ∧
      out = supply mi decision := by
  cases find : lookup ws ready id with
  | none =>
    simp [requested, Machine.preflight, arity, find, Step.Reserve] at h
    exact ⟨_, .missing, h⟩
  | some d =>
    by_cases short : q.data.length < d.sig.inputs
    · simp [requested, Machine.preflight, arity, find, short, Step.Reserve] at h
      exact ⟨_, .short short, h⟩
    by_cases full : b.data.toNat < q.data.length - d.sig.inputs + d.sig.outputs
    · simp [requested, Machine.preflight, arity, find, short, full, Step.Reserve] at h
      exact ⟨_, .full (by omega) full, h⟩
    rw [requested_some find (by omega) (by omega)] at h
    cases out with
    | none => exact ⟨_, .refused (by omega) (by omega) h, rfl⟩
    | some next => exact ⟨_, .granted (by omega) (by omega) h, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs
