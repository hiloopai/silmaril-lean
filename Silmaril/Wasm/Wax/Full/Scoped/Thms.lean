module

public import Silmaril.Wasm.Wax.Full.Scoped.Exports.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Thms
import Silmaril.Wasm.Validation.Intrinsic.Thms
public import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! The bottom arrow uses production default options. The bridge already discards layout.
Core erasure stays exact. Field-order normalization is explicit at the comparison boundary. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Scoped

open Validation.Intrinsic.Numeric Decompile.RoundTrip Decompile.ExportOrder

/-- Append parts in a frozen context. Source function names advance by the left length. -/
theorem Functions.erase_append {h ds es} (xs : Functions h ds) (ys : Functions h es) (start : Nat) :
    (xs.append ys).erase start = xs.erase start ++ ys.erase (start + ds.length) := by
  induction xs generalizing start with
  | nil => rfl
  | cons f fs ih => simp [append, erase, ih, Nat.add_assoc, Nat.add_comm]

theorem Functions.compile_append {h ds es} (xs : Functions h ds) (ys : Functions h es) :
    (xs.append ys).compile.erase = xs.compile.erase ++ ys.compile.erase := by
  induction xs with
  | nil => rfl
  | cons f fs ih => exact congrArg (List.cons (h.function _ f.locals f.body.compile).erase) ih

def Commutes {h} (m : Module h) : Prop :=
  compileCore m.erase = .ok m.compile.erase

/-- Only the expected exports are regrouped. Comparing two normalized outputs
would fail to detect a wrong ordering from the production compiler. -/
def FieldCommutes {h} (m : Module h) : Prop :=
  compileCore m.erase = .ok (withFieldOrderExports m.compile.erase)

theorem FieldCommutes.exact_iff {h} {m : Module h} (square : FieldCommutes m) :
    Commutes m ↔ ExportsInFieldOrder m.compile.erase := by
  unfold FieldCommutes at square
  rw [Commutes, square, Except.ok.injEq, withFieldOrderExports_eq_self_iff]

theorem FieldCommutes.lookup {h} {m : Module h} (square : FieldCommutes m)
    (size : h.imports.length + h.defs.length ≤ 2 ^ 32) (name : String) :
    (compileCore m.erase).map (fun w => w.exports.find? (·.name == name)) =
      .ok (m.compile.erase.exports.find? (·.name == name)) := by
  rw [show compileCore m.erase = _ from square, Except.map, m.exportLookup size name]

/-- Candidate input domain for the numeric fragment. No restriction on export order or aliases. -/
def DefaultAdmission {h} (m : Module h) : Prop :=
  h.imports.length + h.defs.length ≤ 2 ^ 32 ∧ ∃ text, Lower.lowerModule m.erase = .ok text

/-- Open obligation for arbitrary export order. -/
def Task.fieldOrderSquare : Prop :=
  ∀ (h : Header) (m : Module h), DefaultAdmission m → FieldCommutes m

/-- Open exact square on the fixed points of the existing field-order policy. -/
def Task.defaultSquare : Prop :=
  ∀ (h : Header) (m : Module h), DefaultAdmission m → ExportsInFieldOrder m.compile.erase → Commutes m

theorem defaultSquare_of_fieldOrderSquare (square : Task.fieldOrderSquare) : Task.defaultSquare :=
  fun h m ok canonical => (square h m ok).exact_iff.mpr canonical

theorem lowered_of_compileCore {ast w} (compiled : compileCore ast = .ok w) :
    ∃ text, Lower.lowerModule ast = .ok text := by
  cases eq : Lower.lowerModule ast with
  | ok t => exact ⟨t, rfl⟩
  | error _ => rw [compileCore, eq] at compiled; cases compiled

theorem Module.valid {h} (m : Module h) : Validation.ModuleOk m.compile.erase h.interface :=
  m.compile.sound

theorem Module.validates {h} (m : Module h) :
    Validation.validate? m.compile.erase = some h.interface :=
  Validation.validate?_complete m.valid

end Silmaril.Wasm.Wax.Full.Scoped
