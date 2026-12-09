module

public import Silmaril.Wasm.Validation.Check.ValidateFinal

@[expose] public section

/-! # Numeric function signatures and their type section

A `NumSig` is a single-result numeric function signature `(params, result)`. The parameters and
the result may be any numeric type (`i32`, `i64`, `f32`, `f64`).

* `sigRec s` is the Wasm type of `s` as its own rec group: one final subtype, no supertypes, with
  function type `params → [result]`.
* `nums l` is a list of numeric types as a validation-level value-type sequence.
* `sigDef s` is the defined type that the production type-section checker produces for that rec
  group: the rolled group of the one subtype `func (nums params) (nums [result])`, at position 0.

`NumSig.Thms` proves that production `typesCheck?` on `sigs.map sigRec` returns exactly
`sigs.map sigDef`, in any context and for any list, duplicates included. It also gives index
lookup and `funcOfDef?` on the returned definitions. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation

/-- A single-result numeric function signature: parameter types and result type. -/
abbrev NumSig := List Silmaril.Wasm.NumType × Silmaril.Wasm.NumType

/-- The Wasm subtype of a signature: final, no supertypes, `params → [result]`. -/
def sigSub (s : NumSig) : Silmaril.Wasm.SubType :=
  ⟨true, [], .func ⟨s.1.map (.num ·), [.num s.2]⟩⟩

/-- The signature as its own rec group. -/
def sigRec (s : NumSig) : Silmaril.Wasm.RecType := ⟨[sigSub s]⟩

/-- Numeric types as a validation-level value-type sequence. -/
def nums (l : List Silmaril.Wasm.NumType) : Ty (.list .val) := Ty.ofList (l.map (Ty.num ·))

/-- The validation-level subtype of a signature. -/
def sigCSub (s : NumSig) : CSubType := .sub true .nil (.func (nums s.1) (nums [s.2]))

/-- The defined type of a signature: its rolled one-member rec group, at position 0. -/
def sigDef (s : NumSig) : DefType := .defn (.group (.cons (sigCSub s) .nil)) 0

end Silmaril.Wasm.Wax.Full.Decompile.Param
