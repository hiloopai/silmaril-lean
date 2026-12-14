module

public import Silmaril.Calculi.Forth.Typed.Defs

/-! # The machine's own stack shuffles act on sorts and values alike -/

namespace Silmaril.Calculi.Forth.Typed.Proofs

variable {A P T : Type} {S : Spec A P T}

public theorem shuffle {op : StackOp} {i o tail : Shape T} {xs : List A}
    (h : op.apply i = .ok o) (hx : Fits S (i ++ tail) xs) :
    ∃ ys, op.apply xs = .ok ys ∧ Fits S (o ++ tail) ys := by
  unfold StackOp.apply at h
  split at h <;> cases h
  all_goals cases hx with | cons a rest =>
    first
    | exact ⟨_, rfl, .cons a (.cons a rest)⟩
    | exact ⟨_, rfl, rest⟩
    | cases rest with | cons b rest =>
      first
      | exact ⟨_, rfl, .cons b (.cons a rest)⟩
      | exact ⟨_, rfl, .cons b (.cons a (.cons b rest))⟩
      | exact ⟨_, rfl, .cons a rest⟩
      | exact ⟨_, rfl, .cons a (.cons b (.cons a rest))⟩
      | exact ⟨_, rfl, .cons a (.cons b (.cons a (.cons b rest)))⟩
      | exact ⟨_, rfl, rest⟩
      | cases rest with | cons c rest => exact ⟨_, rfl, .cons c (.cons a (.cons b rest))⟩

end Silmaril.Calculi.Forth.Typed.Proofs
