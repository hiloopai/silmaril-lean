module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms

/-! # Linking and physical stack bounds across a builtin call -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs

open Core Numerics

variable {b : Bounds} {ws : Words.Table} {ready : Bool} {P : Profile} {ma : Nat} {mi next : MemInst} {im : Image}
  {d : Words.Descriptor} {sig : Words.Signature}

theorem check_call (h : check P ma mi im b ws ready (.call d next)) :
    lookup ws ready (selector im) = some d ∧ d.sig.inputs ≤ (im (.hdr .sp)).toNat ∧
    (im (.hdr .sp)).toNat - d.sig.inputs + d.sig.outputs ≤ b.data.toNat ∧
    Step.Reserve P ma mi (need (im (.hdr .sp)).toNat d.sig) (some next) := by
  unfold check at h
  generalize lookup ws ready (selector im) = word at *
  cases h with | granted hp hq hg => exact ⟨rfl, hp, hq, hg⟩

theorem reservation (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (inp : sig.inputs ≤ (im (.hdr .sp)).toNat)
    (cap : (im (.hdr .sp)).toNat - sig.inputs + sig.outputs ≤ b.data.toNat)
    (grant : Step.Reserve P ma mi (need (im (.hdr .sp)).toNat sig) (some next)) :
    Memory.Rep next im ∧ next.type.limits.max = mi.type.limits.max ∧
    next.pages = max mi.pages (Memory.pagesFor ((im (.hdr .sp)).toNat - sig.inputs + sig.outputs)) ∧
    ∀ j < max sig.inputs sig.outputs,
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits next.pages := by
  let n := (im (.hdr .sp)).toNat - sig.inputs + sig.outputs
  have small : n < 2 ^ 32 := Nat.lt_of_le_of_lt cap b.data.isLt
  have old := live.data
  have rep' := Step.reserve_rep rep grant
  have bound := Step.effect_max rep (Step.Effect.commit (ws := []) (out := next) grant rfl)
  have pages : next.pages = max mi.pages (Memory.pagesFor n) := by
    by_cases inc : sig.inputs < sig.outputs
    · rw [need, ite_eq_left inc] at grant
      change Room.Grant P ma mi (BitVec.ofNat 32 (n - 1)) (some next) at grant
      have pos : 0 < n := by unfold n; omega
      rw [grant.pages, Room.required, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.sub_add_cancel pos]
      rfl
    · simp only [need, ite_eq_right inc, Step.Reserve, Option.some.injEq] at grant
      subst next
      unfold Memory.pagesFor n
      omega
  refine ⟨rep', bound, pages, ?_⟩
  intro j hj
  rw [Memory.slot_fits, pages]
  have lt := (im (.hdr .sp)).isLt
  have hj' : (im (.hdr .sp)).toNat - sig.inputs + j < 2 ^ 32 := by unfold n at small; omega
  have eq : (BitVec.ofNat 32 sig.inputs).toNat = sig.inputs := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rwa [eq])), eq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega), Nat.mod_eq_of_lt hj']
  unfold Memory.pagesFor n
  omega

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs
