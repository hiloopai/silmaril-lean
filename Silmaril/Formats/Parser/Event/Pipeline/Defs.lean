module

public import Silmaril.Formats.Parser.Event.Incremental.Defs

/-!
# Serial composition of incremental readers

The downstream reader sees committed output before the upstream verdict.
A downstream error on that output wins, even if the upstream step or EOF
also reports an error. Only successful upstream EOF followed by successful
delivery triggers downstream EOF. Errors retain their stage of origin.
-/

@[expose] public section

namespace Silmaril.Formats.Parser.Event.Machine

variable {S I T R O X Y : Type _}

/-- Deliver one batch. The successful upstream value can be a state or
the terminal unit value. -/
def deliver (d : Machine R T O Y) (r : R) (batch : Except X S × List T) :
    Except (Sum X Y) (S × R) × List O :=
  let next := d.feed (.ok r) batch.2
  let status := match next.1, batch.1 with
    | .error y, _ => .error (.inr y)
    | .ok _, .error x => .error (.inl x)
    | .ok r', .ok s => .ok (s, r')
  (status, next.2)

/-- Deliver the final upstream batch before closing the downstream reader. -/
def deliverFinal (d : Machine R T O Y) (r : R) (batch : Except X Unit × List T) :
    Except (Sum X Y) Unit × List O :=
  match d.deliver r batch with
  | (.error e, out) => (.error e, out)
  | (.ok (_, r'), out) =>
    let last := d.finish r'
    (last.1.mapError Sum.inr, out ++ last.2)

/-- Consume intermediate symbols as each upstream step commits them. -/
def pipe (u : Machine S I T X) (d : Machine R T O Y) :
    Machine (S × R) I O (Sum X Y) where
  init := (u.init, d.init)
  step states i := d.deliver states.2 (u.step states.1 i)
  finish states := d.deliverFinal states.2 (u.finish states.1)

end Silmaril.Formats.Parser.Event.Machine
