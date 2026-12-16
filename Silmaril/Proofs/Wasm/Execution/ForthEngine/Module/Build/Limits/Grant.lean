module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Limits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Room.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect

/-! Allocation at a declared ceiling and refusal by the current profile. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
open Core Numerics
variable {P : Profile} {i : Cell} {ma : Nat} {mi : MemInst} {cap : Option Nat}
  {out : Option MemInst}

private theorem over_max (h : PageLimit mi cap) (hi : i < maxSlots) :
    (∃ m, mi.type.limits.max = some m ∧ m.val < Room.required i) ↔
      cap.getD 65536 < Room.required i := by
  rw [← h.declared]
  cases mi.type.limits.max with
  | none => simp [Nat.not_lt.mpr (Room.required_le hi)]
  | some m => simp

theorem refusal_iff (h : PageLimit mi cap) (hi : i < maxSlots) :
    Room.Grant P ma mi i none ↔ mi.pages < Room.required i ∧
      (P.growMayFail .memory ma mi.pages (Room.required i - mi.pages) ∨
        cap.getD 65536 < Room.required i) := by
  rw [Room.Grant.none_iff h.addr hi, over_max h hi]

theorem over_limit (h : PageLimit mi cap) (hi : i < maxSlots)
    (full : cap.getD 65536 < Room.required i) :
    Room.Grant P ma mi i out ↔ out = none := by
  have need := Nat.lt_of_le_of_lt h.bounded full
  constructor
  · intro g
    cases g with
    | enough fit => omega
    | fail => rfl
    | grow _ hg _ =>
      obtain ⟨m, hm, lt⟩ := (over_max h hi).mpr full
      unfold MemInst.grow? at hg
      dsimp only at hg
      split at hg
      · rename_i ok
        have le := ok.2 m hm
        change mi.pages + (Room.required i - mi.pages) ≤ m.val at le
        omega
      · cases hg
  · rintro rfl
    exact (refusal_iff h hi).mpr ⟨need, .inr full⟩

theorem commit_over_limit (h : PageLimit mi cap) (hi : i < maxSlots)
    (full : cap.getD 65536 < Room.required i)
    {writes : List (Loc × Cell)} {im next : Image} {mem : MemInst} {st : Status} :
    Step.Effect P ma mi im (.commit (some i) writes) mem next st ↔
      mem = mi ∧ next = im ∧ st = .allocation := by
  constructor
  · intro e
    cases e with
    | fail => exact ⟨rfl, rfl, rfl⟩
    | commit g _ => cases (over_limit h hi full).mp g
  · rintro ⟨rfl, rfl, rfl⟩
    exact .fail ((over_limit h hi full).mpr rfl)

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
