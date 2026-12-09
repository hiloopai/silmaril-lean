module

public import Silmaril.Formats.Parser.Event.Incremental.Defs

public section

namespace Silmaril.Proofs.Formats.Parser.Event

open Silmaril.Formats.Parser.Event

universe u v w x
variable {S : Type u} {I : Type v} {O : Type w} {Err : Type x} (m : Machine S I O Err)

theorem feed_append (s : Except Err S) (xs ys : List I) :
    m.feed s (xs ++ ys) =
      let a := m.feed s xs
      let b := m.feed a.1 ys
      (b.1, a.2 ++ b.2) := by
  induction xs generalizing s with
  | nil => cases s <;> simp [Machine.feed]
  | cons i is ih => cases s <;> simp [Machine.feed, ih, List.append_assoc]

theorem feedChunks_eq (s : Except Err S) (chunks : List (List I)) :
    m.feedChunks s chunks = m.feed s chunks.flatten := by
  induction chunks generalizing s with
  | nil => cases s <;> simp [Machine.feedChunks, Machine.feed]
  | cons c cs ih => simp [Machine.feedChunks, ih, feed_append]

end Silmaril.Proofs.Formats.Parser.Event
