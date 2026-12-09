module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreDiff.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Compose.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreDiff.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Compose.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Corpus.Data

/-! # Checked differential: T5 against the certified Core validator

Two corpora go through `decodeCheck` (decoder, then `checkModule`) and `coreDiff`
(T5 against `Bridge.validateCore?`, on the common profile only):

* **The decompilation conformance corpus** (`Binary.Decode.ModuleCorpus.Data`, 118
  modules). It has 8 malformed, 16 excluded from the profile, 92 `agreeValid`, 2
  `agreeInvalid`, 0 `unsupported` and 0 `disagree`.
  - Every excluded module is named with its class.
  - T5's own verdict on the excluded modules is `ok`, recorded separately and not
    compared.
  - On the agreeing modules the custom-descriptors flag does not change T5's verdict.
  - The metadata verdict is `ok` on every decodable module, kept apart from validity.
* **Synthetic Core-profile bodies** around the reachable/unreachable boundary. They cover
  dead code, `select` at the bottom type, `br`, `br_table` arity, `try_table` labels,
  `return`, locals, `ref.func` declarations, `br_on_non_null` (including on the bottom
  type), `br_on_cast`/`br_on_cast_fail` (label matching, nullability of the failure type)
  and the extern/any conversions (nullability, the `any` hierarchy, the bottom type).
  Each has a pinned class.

This is evidence on these inputs only. No theorem states that the two validators agree.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.CoreDiffTests

meta section

open Target

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : ByteArray :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (hexDigit a * 16 + hexDigit b).toUInt8 :: go rest
    | _ => []
  ⟨(go s.toList).toArray⟩

def corpus : List (String × String) := Binary.Decode.ModuleCorpus.Data.entries

/-- The class of each corpus module: `malformed` (decoder error), or its `coreDiff` class. -/
def classOf (hex : String) : String :=
  match decodeCheck (unhex hex) false with
  | .error _ => "malformed"
  | .ok r => (coreDiff r.decoded.output.payload).tag

def tally : List (String × Nat) :=
  ["malformed", "excluded", "unsupported", "agreeValid", "agreeInvalid", "disagree"].map fun t =>
    (t, (corpus.filter fun (p : String × String) => classOf p.2 == t).length)

/-! ## The decompilation corpus (118 modules) -/

#guard corpus.length == 118
#guard tally == [("malformed", 8), ("excluded", 16), ("unsupported", 0), ("agreeValid", 92),
  ("agreeInvalid", 2), ("disagree", 0)]

/-- Every module whose class is not `agreeValid`, with its class. -/
def others : List (String × String) :=
  (corpus.filter fun (p : String × String) => classOf p.2 != "agreeValid").map
    fun (p : String × String) => (p.1, classOf p.2)

#guard others == [
  ("exceptions/legacy_delegate.wat", "malformed"), ("exceptions/legacy_nested.wat", "excluded"),
  ("exceptions/legacy_rethrow.wat", "malformed"), ("exceptions/legacy_try.wat", "excluded"),
  ("memory-proposals/atomics_memory64.wat", "excluded"),
  ("memory-proposals/atomics_rmw.wat", "excluded"),
  ("memory-proposals/atomics_sync.wat", "excluded"),
  ("memory-proposals/custom_page_sizes.wat", "excluded"),
  ("memory-proposals/wasm_init_memory.wat", "excluded"),
  ("memory-proposals/wide_arithmetic.wat", "excluded"),
  ("rejects/bad_version.wasm", "malformed"), ("rejects/count_mismatch.wasm", "malformed"),
  ("rejects/export_name_not_utf8.wasm", "malformed"), ("rejects/leb_too_long.wasm", "malformed"),
  ("rejects/local_out_of_range.wasm", "agreeInvalid"),
  ("rejects/section_overrun.wasm", "malformed"),
  ("rejects/type_mismatch.wasm", "agreeInvalid"), ("rejects/unknown_section.wasm", "malformed"),
  ("stack-switching/async_await.wat", "excluded"), ("stack-switching/cont_refs.wat", "excluded"),
  ("stack-switching/generator.wat", "excluded"), ("stack-switching/partial_apply.wat", "excluded"),
  ("stack-switching/resume_throw.wat", "excluded"),
  ("stack-switching/scheduler.wat", "excluded"),
  ("stack-switching/state_effect.wat", "excluded"),
  ("stack-switching/symmetric_switch.wat", "excluded")]

/-! ### Off the profile: T5's own verdicts, not compared with Core

The 16 excluded modules use legacy exceptions, threads, custom page sizes, wide arithmetic
or stack switching. T5 validates every one of them (`ok`). No Core comparison is made, and
none is claimed. -/

def t5Ok (hex : String) : Bool :=
  match decodeCheck (unhex hex) false with
  | .ok r => match r.validity with | .ok => true | _ => false
  | .error _ => false

#guard (corpus.filter fun (p : String × String) => classOf p.2 == "excluded").all
  fun (p : String × String) => t5Ok p.2

-- On the profile, the custom-descriptors flag does not change T5's verdict here.
#guard (corpus.filter fun (p : String × String) => (classOf p.2).startsWith "agree").all
  fun (p : String × String) => match decodeCheck (unhex p.2) false, decodeCheck (unhex p.2) true with
    | .ok r, .ok r' => r.validity == r'.validity
    | _, _ => false

-- The metadata verdict on every decodable corpus module is `ok` (kept apart from
-- validity).
#guard corpus.all fun (p : String × String) => match decodeCheck (unhex p.2) false with
  | .ok r => r.metadata.toBool
  | .error _ => true

/-! ## Synthetic Core-profile modules at the reachable/unreachable boundary

One function of type `[] → [i32]` (with one `i32` local), so each body is compared on
the profile. -/

def i32c (i : Int) : BInstr := .const (.i32 (UInt32.ofInt i))
def i64c (i : Int) : BInstr := .const (.i64 (UInt64.ofInt i))

def oneFn (body : List BInstr) (extra : List Target.Elem := []) : Target.Module where
  types := [#[(none, { typ := .func ⟨#[], #[.i32]⟩, supertype := none, final := true })]]
  functions := [0]
  code := [⟨[.i32], body⟩]
  elem := extra

def cases : List (String × List BInstr × String) := [
  ("const", [i32c 1], "agreeValid"),
  ("type mismatch", [i64c 1], "agreeInvalid"),
  ("missing result", [], "agreeInvalid"),
  ("extra value", [i32c 1, i32c 2], "agreeInvalid"),
  ("unknown local", [.localGet 5], "agreeInvalid"),
  ("unknown label", [.block () none [.br 3], i32c 0], "agreeInvalid"),
  ("br_if", [.block () (some (.valType .i32)) [i32c 7, i32c 1, .brIf 0]], "agreeValid"),
  ("unreachable then anything", [.unreachable, .binOp (.i64 .add), .drop, i32c 0],
    "agreeValid"),
  ("unreachable; select; ref.is_null", [.unreachable, .select none, .refIsNull], "agreeValid"),
  ("unreachable; select; i32.eqz", [.unreachable, .select none, .unOp (.i32 .eqz)],
    "agreeValid"),
  ("untyped select of references",
    [.refNull .func, .refNull .func, i32c 1, .select none, .drop, i32c 0], "agreeInvalid"),
  ("br leaves a polymorphic stack",
    [.block () (some (.valType .i32)) [.br 0, .binOp (.f32 .add)]], "agreeInvalid"),
  ("br with value then dead code", [.block () (some (.valType .i32)) [i32c 1, .br 0, .drop]],
    "agreeValid"),
  ("br_table, same arity", [.block () (some (.valType .i32)) [.block () (some (.valType .i32))
      [i32c 1, i32c 0, .brTable [0] 1]]], "agreeValid"),
  ("br_table, arity mismatch", [.block () none [.block () (some (.valType .i32))
      [i32c 1, i32c 0, .brTable [0] 1]], i32c 0], "agreeInvalid"),
  ("try_table catch_all", [.block () none [.tryTable () none [.catchAll 0] [.nop]], i32c 0],
    "agreeValid"),
  ("try_table catch_all to a valued label",
    [.block () (some (.valType .i32)) [.tryTable () none [.catchAll 0] [.nop], i32c 0]],
    "agreeInvalid"),
  ("local.set then get", [i32c 3, .localSet 0, .localGet 0], "agreeValid"),
  ("return early", [i32c 1, .return, .drop], "agreeValid"),
  ("return wrong type", [i64c 1, .return], "agreeInvalid"),
  ("br_on_non_null", [.block () (some (.valType (.ref ⟨false, .func⟩)))
      [.refNull .func, .brOnNonNull 0, .unreachable], .drop, i32c 0], "agreeValid"),
  ("br_on_non_null to a numeric label", [.block () (some (.valType .i32))
      [i32c 1, .refNull .func, .brOnNonNull 0, .drop, i32c 0]], "agreeInvalid"),
  ("br_on_non_null on the bottom type", [.block () (some (.valType (.ref ⟨false, .func⟩)))
      [.unreachable, .brOnNonNull 0, .unreachable], .drop, i32c 0], "agreeValid"),
  ("br_on_cast", [.block () (some (.valType (.ref ⟨false, .i31⟩)))
      [.refNull .any, .brOnCast 0 ⟨true, .any⟩ ⟨false, .i31⟩, .drop, i32c 0, .refI31],
      .drop, i32c 0], "agreeValid"),
  ("br_on_cast to a mismatched label", [.block () (some (.valType (.ref ⟨false, .i31⟩)))
      [.refNull .any, .brOnCast 0 ⟨true, .any⟩ ⟨false, .eq⟩, .drop, i32c 0, .refI31],
      .drop, i32c 0], "agreeInvalid"),
  ("br_on_cast_fail", [.block () (some (.valType (.ref ⟨true, .any⟩)))
      [.refNull .any, .brOnCastFail 0 ⟨true, .any⟩ ⟨false, .i31⟩, .drop, .refNull .any],
      .drop, i32c 0], "agreeValid"),
  ("br_on_cast_fail: the failure keeps nullability", [.block ()
      (some (.valType (.ref ⟨false, .any⟩)))
      [.refNull .any, .brOnCastFail 0 ⟨true, .any⟩ ⟨false, .i31⟩, .drop, .unreachable],
      .drop, i32c 0], "agreeInvalid"),
  ("extern.convert_any keeps nullability", [.block () (some (.valType (.ref ⟨true, .extern⟩)))
      [.refNull .any, .externConvertAny], .drop, i32c 0], "agreeValid"),
  ("extern.convert_any of a non-null i31", [.block () (some (.valType (.ref ⟨false, .extern⟩)))
      [i32c 3, .refI31, .externConvertAny], .drop, i32c 0], "agreeValid"),
  ("extern.convert_any: a null operand is not non-null", [.block ()
      (some (.valType (.ref ⟨false, .extern⟩))) [.refNull .any, .externConvertAny], .drop, i32c 0],
      "agreeInvalid"),
  ("extern.convert_any of a function reference", [.refNull .func, .externConvertAny, .drop,
      i32c 0], "agreeInvalid"),
  ("any.convert_extern round trip", [.refNull .any, .externConvertAny, .anyConvertExtern, .drop,
      i32c 0], "agreeValid"),
  ("conversions on the bottom type", [.block () (some (.valType (.ref ⟨false, .any⟩)))
      [.unreachable, .externConvertAny, .anyConvertExtern], .drop, i32c 0], "agreeValid")]

#guard cases.all fun (_, b, want) => (coreDiff (oneFn b)).tag == want

-- `ref.func` needs a declaration, on both sides.
#guard (coreDiff (oneFn [.refFunc 0, .drop, i32c 0])).tag == "agreeInvalid"
#guard (coreDiff (oneFn [.refFunc 0, .drop, i32c 0]
  [{ type := ⟨false, .func⟩, init := [[.refFunc 0]], mode := .declare }])).tag == "agreeValid"

end

end Silmaril.Wasm.Wax.Full.Validate.CoreDiffTests
