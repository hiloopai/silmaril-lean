module

public import Silmaril.Formats.JsonWire.Sax.Defs

public section

namespace Silmaril.Proofs.Formats.JsonWire.Sax

open Silmaril.Formats JsonWire JsonWire.Sax

variable {N : Type}

private def close : JsonIx → List (Event N)
  | .val => []
  | .arr => [.endArray]
  | .obj => [.endObject]

private def framed {i : JsonIx} (xs : Syn N i) := events xs ++ close i

private theorem sound (f : Nat) {i : JsonIx} {es r : List (Event N)} {v : Syn N i}
    (h : readAux f i es = some (v, r)) : es = events v ++ close i ++ r := by
  induction f generalizing i es r with
  | zero => simp [readAux] at h
  | succ f ih =>
    cases i <;> cases es <;> (try cases ‹Event N›) <;>
      simp [readAux, Option.bind_eq_some_iff] at h
    all_goals grind [events, close]

private theorem nonempty (v : Ast N) : 0 < (events v).length := by
  cases v <;> simp [events]

private theorem complete {i : JsonIx} (v : Syn N i) (f : Nat) (r : List (Event N))
    (hf : 2 * (events v ++ close i).length ≤ f) :
    readAux f i (events v ++ close i ++ r) = some (v, r) := by
  induction v generalizing f r with
  | scalar s | nil | objNil =>
    cases f <;> simp_all [events, close, readAux]
  | list xs ih | map xs ih =>
    cases f with
    | zero => simp [events, close] at hf
    | succ f =>
      have h := ih f r (by simp [events, close] at hf ⊢; omega)
      simp [close] at h
      simp [events, close, readAux, h]
  | cons v xs iv ix | objCons _ v xs iv ix =>
    have hv := nonempty v
    cases f with
    | zero => simp [events, close] at hf
    | succ f =>
      have ht := ix f r (by simp [events, close] at hf ⊢; omega)
      have hh := iv f (framed xs ++ r) (by simp [events, close] at hf ⊢; omega)
      cases v <;> simp [framed, events, close] at ht hh ⊢ <;> simp [readAux, hh, ht]

theorem readPrefix?_eq_some_iff (es : List (Event N)) (v : Ast N) (r : List (Event N)) :
    readPrefix? es = some (v, r) ↔ es = events v ++ r := by
  constructor
  · intro h
    simpa [close] using sound _ h
  · rintro rfl
    simpa [readPrefix?, close] using
      complete v (2 * (events v ++ r).length + 1) r (by simp [close]; omega)

theorem read?_eq_some_iff (es : List (Event N)) (v : Ast N) :
    read? es = some v ↔ es = events v := by
  simp [read?, Option.bind_eq_some_iff, readPrefix?_eq_some_iff, and_left_comm]

end Silmaril.Proofs.Formats.JsonWire.Sax
