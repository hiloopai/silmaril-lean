module

public import Silmaril.Formats.JsonWire.Sax.Defs
import Silmaril.Proofs.Formats.JsonWire.Sax.Reader

public section

namespace Silmaril.Formats.JsonWire.Sax

variable {N : Type}

/-- A successful read consumes exactly the structural events of the returned tree. -/
theorem readPrefix?_eq_some_iff (es : List (Event N)) (v : Ast N) (r : List (Event N)) :
    readPrefix? es = some (v, r) ↔ es = events v ++ r :=
  Proofs.Formats.JsonWire.Sax.readPrefix?_eq_some_iff es v r

/-- Both round trips, including rejection of every stream outside the image of `events`. -/
theorem read?_eq_some_iff (es : List (Event N)) (v : Ast N) :
    read? es = some v ↔ es = events v :=
  Proofs.Formats.JsonWire.Sax.read?_eq_some_iff es v

@[simp] theorem read?_events (v : Ast N) : read? (events v) = some v :=
  (read?_eq_some_iff _ _).2 rfl

theorem events_injective : Function.Injective (events : Ast N → List (Event N)) := by
  intro v w h
  simpa using congrArg read? h

end Silmaril.Formats.JsonWire.Sax
