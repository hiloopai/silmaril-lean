module

public import Silmaril.Dwarf.Bindings.Constants.Defs
import Silmaril.Dwarf.Bindings.Projection.Thms
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Constants
open Silmaril.Dwarf Silmaril.Dwarf.Bindings

private theorem bind_ok {α β ε : Type} (r : Except ε α) (f : α → Except ε β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

variable {spec : Constant.Spec} {a : Info.Attribute} {bs : List UInt8}

theorem pattern_lt {x : Int} (fit : spec.Fits x) : spec.pattern x < spec.modulus := by
  unfold Constant.Spec.Fits at fit
  unfold Constant.Spec.pattern
  split at fit <;> split <;> omega

theorem encode_sound (ok : Constant.encode spec a = .ok bs) : Constant.Encoded spec a bs := by
  unfold Constant.encode at ok
  split at ok
  · contradiction
  next size =>
    split at ok
    · contradiction
    next named =>
      refine ⟨by omega, by omega, by omega, ?_⟩
      split at ok
      next block =>
        split at ok
        next data h =>
          split at ok
          next eq =>
            cases ok
            exact ⟨eq, .inl ⟨block, h⟩⟩
          next => split at ok <;> contradiction
        next => contradiction
      next =>
        obtain ⟨x, value, h⟩ := (bind_ok ..).mp ok
        split at h
        next fit =>
          cases h
          exact ⟨Wire.encode_length .., .inr ⟨x, value, fit,
            Wire.decode_encode _ _ _ (pattern_lt fit)⟩⟩
        next => contradiction

theorem validateConstant_sound {cat : Info.Catalog} {profile : Info.Profile} {tables : LocalTables}
    {id : DieId} {pc : Nat} {m : Location.Machine} {truth : Result (Observation Location.Expected)}
    (ok : validateConstant cat profile tables id pc spec m truth = .ok ()) :
    pc = m.pc ∧ ∃ b t a bs expected, Projection.Describes cat tables id b ∧
      Info.AtDestination cat (.info id.object id.offset) t ∧
      t.die.attribute 2 = none ∧ t.die.attribute 0x1c = some a ∧
      Constant.Encoded spec a bs ∧ b.owner.Active pc ∧ expected.bits = 8 * spec.bytes ∧
      truth = .ok (b.observe expected) ∧
      Location.AtPCTrue b.locationScope (.single (.whole (.implicit bs))) m none expected := by
  unfold validateConstant at ok
  by_cases same : pc = m.pc
  · subst pc
    cases truth with
    | error err => simp [Except.mapError, bind, Except.bind] at ok
    | ok obs =>
      by_cases width : obs.value.bits = 8 * spec.bytes
      · simp [Except.mapError, bind, Except.bind, width] at ok
        obtain ⟨_, _, b, _, _, desc, xs, row, e, ls, rows, _, unique, active, ht, hl, agrees⟩ :=
          validateDie_sound ok
        have hb : row = b := by simpa [← Except.ok.inj rows] using unique.1
        subst row
        have idEq : b.entity.die = id := of_decide_eq_true unique.2.1.1
        rw [idEq] at hl
        obtain ⟨t, a, dest, found, decoded⟩ := concreteStorage_sound hl
        cases hc : Constant.encode spec a with
        | error err => simp [Constant.storage, hc, Except.map] at decoded
        | ok bs =>
          have enc := encode_sound hc
          simp [Constant.storage, hc, Except.map] at decoded
          subst ls
          rcases found with ⟨loc, _⟩ | ⟨noLoc, val⟩
          · have := List.find?_some loc
            simp [enc.1] at this
          · rw [Except.ok.inj ht] at width
            exact ⟨rfl, b, t, a, bs, e, desc, dest, noLoc, val, enc, active, width, ht, agrees⟩
      · simp [Except.mapError, bind, Except.bind, width] at ok
  · simp [same, bind, Except.bind] at ok

end Silmaril.Proofs.Dwarf.Bindings.Constants
end
