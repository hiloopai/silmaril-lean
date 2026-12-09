module

public import Silmaril.Formats.Cbor.Events.Definite.Defs
public import Silmaril.Formats.Cbor.Events.Thms
import Silmaril.Proofs.Formats.Cbor.Events.Definite.Stack

/-! # Exact validation and reconstruction of definite CBOR event streams -/

public section

namespace Silmaril.Formats.Cbor.Events.Definite

@[simp] theorem run_nil (s : Stack) : run s [] = some s := rfl

theorem run_cons (s : Stack) (e : Event) (es : List Event) :
    run s (e :: es) = (step s e).bind (fun t => run t es) := rfl

/-- Chunk boundaries preserve the residual stack, including failure. -/
theorem run_append (s : Stack) (xs ys : List Event) :
    run s (xs ++ ys) = (run s xs).bind (fun t => run t ys) :=
  Silmaril.Proofs.Formats.Cbor.Events.Definite.run_append s xs ys

/-- One flattened tree discharges exactly one slot in any context. -/
theorem run_value (v : Value) (hv : v.Encodable) (k : Nat) (s : Stack) :
    run (.items k s) v.toEvents = some (slots k s) :=
  Silmaril.Proofs.Formats.Cbor.Events.Definite.run_value v hv k s

theorem valid_iff (es : List Event) :
    valid es = true ↔ ∃ v : Value, v.Encodable ∧ es = v.toEvents :=
  Silmaril.Proofs.Formats.Cbor.Events.Definite.valid_iff es

theorem itemEv_of_valid {es : List Event} (h : valid es = true) : ItemEv es := by
  obtain ⟨v, hv, rfl⟩ := (valid_iff es).1 h
  exact itemEv_toEvents v hv

/-- Reconstruction recovers every encodable tree, and flattening any successful
reconstruction reproduces the input, including every synthetic end. -/
theorem ofEvents_iff (es : List Event) (v : Value) :
    ofEvents es = some v ↔ v.Encodable ∧ es = v.toEvents :=
  Silmaril.Proofs.Formats.Cbor.Events.Definite.ofEvents_iff es v

theorem ofEvents_toEvents (v : Value) (hv : v.Encodable) :
    ofEvents v.toEvents = some v :=
  (ofEvents_iff _ _).2 ⟨hv, rfl⟩

end Silmaril.Formats.Cbor.Events.Definite

end
