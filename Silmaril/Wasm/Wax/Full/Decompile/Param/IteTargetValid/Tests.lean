module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValid.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValid.Thms

/-! # Executable regression tests: the `if` model's payload and its validation

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* Production `Pipeline.validate` accepts `itOutput` on samples, for both `cd`, as
  `validate_itOutput` proves; and it accepts what production resolution of `itLowered`
  returns.
* Negative controls: the validator rejects the payload when the function type returns `i64`,
  and when the `if` has no result. So these checks are not vacuous.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValidTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def samples : List (BTree × BTree × BTree) :=
  [(.local 0, .local 1, .local 0),
   (.bin .add (.local 0) (.local 1), .blk (.bin .rotl (.local 1) (.local 0)), .local 1),
   (.blk (.blk (.local 1)), .bin (.div .signed) (.local 0) (.blk (.local 0)),
    .bin .xor (.blk (.local 1)) (.bin .sub (.local 0) (.local 1)))]

def badSub : Target.BSubType where
  typ := .func { params := #[(none, .i32), (none, .i32)], results := #[.i64] }
  supertype := none
  final := true
  descriptor := none
  describes := none

-- Production validation of the explicit output.
#guard samples.all fun (c, a, b) =>
  (Pipeline.validate false (itOutput c a b)).toBool &&
    (Pipeline.validate true (itOutput c a b)).toBool

-- Production validation of the resolved output.
#guard samples.all fun (c, a, b) =>
  match Resolve.module_ (Pipeline.resolveOptions {}) (itLowered c a b) with
  | .ok out => (Pipeline.validate false out).toBool && (Pipeline.validate true out).toBool
  | .error _ => false

-- Negative control: the function type returns `i64`.
#guard samples.all fun (c, a, b) =>
  let m := itPayload c a b
  Validate.checkModule { m with types := [#[(none, badSub)]] } true != .ok

-- Negative control: the `if` has no result.
#guard samples.all fun (c, a, b) =>
  let m := itPayload c a b
  let code : Target.Code :=
    { locals := [], body := c.bcode32 ++ [.if () none a.bcode32 b.bcode32] }
  Validate.checkModule { m with code := [code] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValidTests
