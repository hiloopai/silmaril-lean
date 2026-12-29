module

public import Silmaril.Formats.Parser.Event.Pipeline.Defs
public import Silmaril.Formats.Parser.Event.Incremental.Thms

public section

namespace Silmaril.Proofs.Formats.Parser.Event

open Silmaril.Formats.Parser.Event
open Machine

variable {S I T R O X Y : Type _} (u : Machine S I T X) (d : Machine R T O Y)

theorem pipe_feed (s : S) (r : R) (xs : List I) :
    (u.pipe d).feed (.ok (s, r)) xs = d.deliver r (u.feed (.ok s) xs) := by
  induction xs generalizing s r with
  | nil => simp [deliver]
  | cons i is ih =>
    have step_eq : (u.pipe d).step (s, r) i = d.deliver r (u.step s i) := rfl
    rw [feed, step_eq, feed]
    cases hu : u.step s i with
    | mk a ts =>
      cases hd : d.feed (.ok r) ts with
      | mk b os =>
        cases a <;> cases b <;> simp [deliver, hd, ih, feed_append]

theorem pipe_run (xs : List I) :
    (u.pipe d).run xs = d.deliverFinal d.init (u.run xs) := by
  unfold run
  rw [show (u.pipe d).init = (u.init, d.init) from rfl, pipe_feed]
  cases hu : u.feed (.ok u.init) xs with
  | mk a ts =>
    cases hd : d.feed (.ok d.init) ts with
    | mk b os =>
      cases a <;> cases b <;> simp [complete, pipe, deliverFinal, deliver, hd, feed_append]
      rename_i s r
      cases (d.feed (.ok r) (u.finish s).2).1 <;> cases (u.finish s).1 <;> simp

theorem pipe_parse? (xs : List I) :
    (u.pipe d).parse? xs = (u.parse? xs).bind d.parse? := by
  unfold parse?
  rw [pipe_run]
  cases hu : u.run xs with
  | mk a ts =>
    cases hd : d.feed (.ok d.init) ts with
    | mk b os =>
      cases a <;> cases b <;> simp [deliverFinal, deliver, hd, run, complete, Except.mapError]
      rename_i r
      cases (d.finish r).1 <;> rfl

end Silmaril.Proofs.Formats.Parser.Event
