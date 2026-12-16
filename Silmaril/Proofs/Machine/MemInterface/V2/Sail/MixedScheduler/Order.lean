module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {o n : Rights} {es : List (Action Nat)} {e f : XEvent Nat} {x : Nat}

private theorem edge {a : Action Nat} (go : Transfer o a n) (x : Nat) : Pass (o x) a (n x) := by
  cases a with
  | mem => exact .inl (congrFun go.1.symm x)
  | sync t op => exact (go x).imp_right fun h => ⟨t, op, rfl, h⟩

private theorem follow {tail : List (Action Nat)}
    (path : Execution Transfer o (es ++ .mem f :: tail) n) (hx : Covers f x) :
    Execution Pass (o x) es (.thread f.thread) := by
  induction es generalizing o with
  | nil =>
    cases path with
    | cons go _ => rw [go.2 x hx]; exact .nil _
  | cons a _ ih =>
    cases path with
    | cons go more => exact .cons (edge go x) (ih more)

theorem overlap_hb {pre tail : List (Action Nat)}
    (word : Execution Transfer o (pre ++ .mem e :: (es ++ .mem f :: tail)) n)
    (he : Covers e x) (hf : Covers f x) : HB e es f := by
  induction pre generalizing o with
  | nil =>
    cases word with
    | cons go more =>
      have h := follow more hf
      rw [go.1, go.2 x he] at h
      exact h
  | cons a _ ih =>
    cases word with
    | cons _ more => exact ih more

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
