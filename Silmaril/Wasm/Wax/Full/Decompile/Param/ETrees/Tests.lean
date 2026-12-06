module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: numeric-signature modules with direct calls

These `#guard`s run in the interpreter. They are executable evidence only, not proofs. (The
kernel-checked witnesses are `decompile_hetero` and `decompile_recursive` in `ETrees.Thms`.)

* A four-function module: a duplicate signature, a heterogeneous call `f_0(5, x_0 + (1 : i64),
  x_1)`, a three-operand self-call, and a zero-argument self-call under `-`. Production
  `Convert.decompile` gives `etreesAst`, and production validation accepts it.
* The typing condition is not vacuous. Swapped operand types, a missing callee and an
  out-of-range local each fail `typesOk`, and production validation rejects each module.
* Argument order: swapping two operands changes the expected AST.
* Value-typed control: a module with an `if` around a block and a call, a block under `+`, and
  nested blocks around an `if` decompiles to `etreesAst` and validates. An `if` with an `i64`
  condition fails `typesOk` and production validation.
* Float constants: a module with negative, infinite, NaN and subnormal constants decompiles and
  validates. A float constant under an integer operator fails `typesOk` and validation.
* Declared locals: a module with declared locals decompiles to `etreesAstL` and validates. The
  index partition `localTy?` reads parameters then declared locals. An out-of-range local and a
  wrongly typed local each fail `typesOkL` and production validation.
* Float binary operators: all seven at both widths decompile and validate. An `f32` operand of
  an `f64` operator fails `typesOk` and validation.
* Float comparisons: all six at both widths decompile and validate with an `i32` result. A
  comparison used as a float result, and mixed-width operands, fail `typesOk` and validation.
* Integer comparisons (all ten at both widths), and `eqz` with `select` at all four numeric types,
  decompile and validate. Mixed `select` operands, an `i64` condition and `eqz` on a float each
  fail `typesOk` and validation.
* Float unary operators: all seven at both widths decompile inline on a local. On a literal or
  a negation, production gives exactly the hoisted form of `term_funop_foldable`: the operand as
  a statement, then the operator on a hole. As root `hoist` bodies, the same trees are in the
  profile and decompile to `etreesAst`. A `hoist` of a non-foldable operand, or below the root,
  is not typed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ETreesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def sA : NumSig := ([.int .i32, .int .i64, .float .f64], .int .i64)
def sB : NumSig := ([.int .i64, .float .f64], .int .i64)
def sC : NumSig := ([], .int .i32)

def mixed : List (String × EFn) :=
  [("a", (sA, .local 1)),
   ("b", (sB, .call 0 [.int .i32 5, .bin .i64 .add (.local 0) (.int .i64 1), .local 1])),
   ("c", (sA, .call 2 [.local 0, .local 1, .local 2])),
   ("d", (sC, .bin .i32 .sub (.call 3 []) (.int .i32 (BitVec.ofInt 32 (-1)))))]

def swapped : List (String × EFn) := [("a", (sB, .call 0 [.local 1, .local 0]))]
def missing : List (String × EFn) := [("a", (sC, .call 5 []))]
def outOfRange : List (String × EFn) := [("a", (([.int .i32], .int .i32), .local 1))]

def decompilesOk (fs : List (String × EFn)) : Bool :=
  match Convert.decompile (etreesMod fs) with
  | .ok a => a == etreesAst fs
  | .error _ => false

def validates (fs : List (String × EFn)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (etreesMod fs)).isSome

#guard typesOk mixed
#guard decompilesOk mixed
#guard validates mixed
#guard [swapped, missing, outOfRange].all fun fs => !typesOk fs && !validates fs
#guard !((ETree.call 0 [.local 0, .local 1]).wax == (ETree.call 0 [.local 1, .local 0]).wax)

def control : List (String × EFn) :=
  [("a", (([.int .i32, .float .f64], .float .f64),
     .ite (.float .f64) (.local 0) (.block (.float .f64) (.local 1)) (.call 0 [.local 0, .local 1]))),
   ("b", (([.int .i32], .int .i32),
     .bin .i32 .add (.block (.int .i32) (.call 1 [.local 0])) (.int .i32 1))),
   ("c", (([.int .i64], .int .i64),
     .call 2 [.block (.int .i64)
       (.block (.int .i64) (.ite (.int .i64) (.int .i32 0) (.local 0) (.int .i64 3)))]))]

def badCond : List (String × EFn) :=
  [("a", (([.int .i64], .int .i64), .ite (.int .i64) (.local 0) (.local 0) (.local 0)))]

#guard typesOk control && decompilesOk control && validates control
#guard !typesOk badCond && !validates badCond

-- Float constants: negative, infinite, NaN and subnormal, as operands, branches and block results.
def floats : List (String × EFn) :=
  [("a", (([.float .f32], .float .f32), .call 0 [.flt .f32 0xBFC00000#32])),
   ("b", (([.float .f64, .int .i32], .float .f64),
     .ite (.float .f64) (.local 1) (.flt .f64 0x7FF0000000000000#64)
       (.call 1 [.flt .f64 0xFFF8000000000001#64, .local 1]))),
   ("c", (([], .float .f32), .block (.float .f32) (.flt .f32 0x00000001#32)))]

#guard typesOk floats && decompilesOk floats && validates floats
-- A float constant where an integer is expected is ill-typed and rejected by validation.
def floatInInt : List (String × EFn) :=
  [("a", (([], .int .i32), .bin .i32 .add (.flt .f32 0#32) (.int .i32 1)))]
#guard !typesOk floatInInt && !validates floatInInt

-- Float binary operators: all seven at both widths.
def fopsAll : List (String × EFn) :=
  [Silmaril.Wasm.FloatBinOp.add, .sub, .mul, .div, .min, .max, .copysign].zipIdx.flatMap fun (o, i) =>
    [(s!"d{i}", (([.float .f64, .float .f64], .float .f64), .fbin .f64 o (.local 0) (.local 1))),
     (s!"s{i}", (([.float .f32, .float .f32], .float .f32), .fbin .f32 o (.local 1) (.local 0)))]
#guard fopsAll.length == 14
#guard typesOk fopsAll && decompilesOk fopsAll && validates fopsAll
-- Mixed widths under a float operator are ill-typed and rejected by validation.
def fopsMixed : List (String × EFn) :=
  [("a", (([.float .f32, .float .f64], .float .f64), .fbin .f64 .add (.local 0) (.local 1)))]
#guard !typesOk fopsMixed && !validates fopsMixed

-- Float comparisons: all six at both widths, each giving an `i32` result.
def fcmpAll : List (String × EFn) :=
  [Silmaril.Wasm.FloatRelOp.eq, .ne, .lt, .gt, .le, .ge].zipIdx.flatMap fun (o, i) =>
    [(s!"d{i}", (([.float .f64, .float .f64], .int .i32), .fcmp .f64 o (.local 0) (.local 1))),
     (s!"s{i}", (([.float .f32, .float .f32], .int .i32), .fcmp .f32 o (.local 1) (.local 0)))]
#guard fcmpAll.length == 12
#guard typesOk fcmpAll && decompilesOk fcmpAll && validates fcmpAll
-- A comparison result used as a float, and mixed-width operands, are ill-typed and rejected.
def fcmpAsFloat : List (String × EFn) :=
  [("a", (([.float .f32], .float .f32), .fcmp .f32 .lt (.local 0) (.local 0)))]
def fcmpMixed : List (String × EFn) :=
  [("a", (([.float .f32, .float .f64], .int .i32), .fcmp .f64 .eq (.local 0) (.local 1)))]
#guard [fcmpAsFloat, fcmpMixed].all fun fs => !typesOk fs && !validates fs

-- Integer comparisons: all ten at both widths, each giving an `i32` result.
def icmpOps : List Silmaril.Wasm.IntRelOp :=
  [.eq, .ne, .lt .signed, .lt .unsigned, .gt .signed, .gt .unsigned, .le .signed, .le .unsigned,
   .ge .signed, .ge .unsigned]
def icmpAll : List (String × EFn) :=
  icmpOps.zipIdx.flatMap fun (o, i) =>
    [(s!"w{i}", (([.int .i64, .int .i64], .int .i32), .icmp .i64 o (.local 0) (.local 1))),
     (s!"n{i}", (([.int .i32, .int .i32], .int .i32), .icmp .i32 o (.local 1) (.local 0)))]
#guard icmpAll.length == 20
#guard typesOk icmpAll && decompilesOk icmpAll && validates icmpAll
-- `eqz` and `select` at every numeric type, including floats as `select` operands.
def selAll : List (String × EFn) :=
  [Silmaril.Wasm.NumType.int .i32, .int .i64, .float .f32, .float .f64].zipIdx.map fun (nt, i) =>
    (s!"s{i}", (([nt, nt, .int .i64], nt), .sel (.local 0) (.local 1) (.eqz .i64 (.local 2))))
#guard typesOk selAll && decompilesOk selAll && validates selAll
-- Ill-typed: mixed `select` operands, an `i64` condition, and `eqz` on a float.
def selMixed : List (String × EFn) :=
  [("a", (([.int .i32, .int .i64, .int .i32], .int .i32), .sel (.local 0) (.local 1) (.local 2)))]
def selCond64 : List (String × EFn) :=
  [("a", (([.int .i32, .int .i32, .int .i64], .int .i32), .sel (.local 0) (.local 1) (.local 2)))]
def eqzFloat : List (String × EFn) :=
  [("a", (([.float .f32], .int .i32), .eqz .i32 (.local 0)))]
#guard [selMixed, selCond64, eqzFloat].all fun fs => !typesOk fs && !validates fs

-- Float unary operators on a local: all seven at both widths decompile inline and validate.
def funopAll : List (String × EFn) :=
  [Silmaril.Wasm.FloatUnOp.abs, .neg, .sqrt, .ceil, .floor, .trunc, .nearest].zipIdx.flatMap
    fun (o, i) =>
      [(s!"d{i}", (([.float .f64], .float .f64), .funop .f64 o (.local 0))),
       (s!"s{i}", (([.float .f32], .float .f32), .funop .f32 o (.local 0)))]
#guard funopAll.length == 14
#guard typesOk funopAll && decompilesOk funopAll && validates funopAll

/-- The decompiled body of the only function of a one-function profile module. -/
def onlyBody (fs : List (String × EFn)) : Option (List (Instr Loc)) :=
  match Convert.decompile (etreesMod fs) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

-- The hazard, exactly as production emits it: a foldable operand (a literal, or a negation) is
-- hoisted, and the operator applies to a hole. With statement prefixes these trees are in the
-- profile, and their body statements are exactly production's.
def sqrtLit : List (String × EFn) :=
  [("a", (([], .float .f32), .funop .f32 .sqrt (.flt .f32 0x40800000#32)))]
def sqrtNeg : List (String × EFn) :=
  [("a", (([.float .f64], .float .f64), .funop .f64 .sqrt (.funop .f64 .neg (.local 0))))]
#guard [sqrtLit, sqrtNeg].all fun fs => typesOk fs && decompilesOk fs && validates fs
#guard onlyBody sqrtLit ==
  some [floatWax .f32 0x40800000#32, funopWax .sqrt Convert.hole]
#guard onlyBody sqrtNeg ==
  some [funopWax .neg (ETree.local 0).wax, funopWax .sqrt Convert.hole]

-- Nested hoisting through binary operators, comparisons and float unary operators:
-- production's cascade, as `ETree.pw` computes it.
def l4 : ETree := .flt .f32 0x40800000#32
def nested : List (String × EFn) :=
  [("right", (([.float .f32], .float .f32), .fbin .f32 .add (.local 0) (.funop .f32 .sqrt l4))),
   ("both", (([.float .f32], .float .f32),
     .fbin .f32 .mul (.funop .f32 .sqrt l4) (.funop .f32 .abs l4))),
   ("deep", (([.float .f32, .float .f32], .int .i32),
     .bin .i32 .add (.fcmp .f32 .lt (.local 0) (.funop .f32 .neg (.funop .f32 .sqrt l4)))
       (.icmp .i32 .eq (.int .i32 1) (.int .i32 2)))),
   ("chain", (([.float .f32], .float .f32),
     .funop .f32 .sqrt (.funop .f32 .neg (.funop .f32 .floor (.local 0)))))]
#guard nested.length == 4
#guard typesOk nested && decompilesOk nested && validates nested
-- The cascade, spelled out for `x_0 + sqrt(4.0)`: `x_0` becomes a statement.
#guard (ETree.fbin .f32 .add (.local 0) (.funop .f32 .sqrt l4)).stmts ==
  [(ETree.local 0).wax, floatWax .f32 0x40800000#32,
   fbinWax .add Convert.hole (funopWax .sqrt Convert.hole)]
-- The old root-only `hoist` is now the same as `funop`, and may be nested.
def hoistNested : List (String × EFn) :=
  [("a", (([.float .f64], .float .f64),
     .fbin .f64 .add (.hoist .f64 .sqrt (.funop .f64 .neg (.local 0))) (.local 0)))]
#guard typesOk hoistNested && decompilesOk hoistNested && validates hoistNested
-- Prefixes through calls, `select`, blocks and `if`, as production emits them.
def sqT : ETree := .funop .f32 .sqrt l4
def s2 : NumSig := ([.float .f32, .float .f32], .float .f32)
def nodes : List (String × EFn) :=
  [("c1", (s2, .call 0 [sqT, .local 1])),
   ("c2", (s2, .call 1 [.local 0, sqT])),
   ("s", (s2, .sel sqT (.local 1) (.int .i32 1))),
   ("b", (s2, .fbin .f32 .add (.block (.float .f32) sqT) (.local 0))),
   ("i", (s2, .ite (.float .f32) (.fcmp .f32 .lt (.local 0) sqT) sqT (.local 1))),
   ("sc", (s2, .sel (.local 0) (.local 1) (.fcmp .f32 .lt (.local 0) sqT)))]
#guard nodes.length == 6
#guard typesOk nodes && decompilesOk nodes && validates nodes
-- The call cascade, spelled out: `x_0` becomes a statement and a hole.
#guard (ETree.call 1 [.local 0, sqT]).stmts ==
  [(ETree.local 0).wax, floatWax .f32 0x40800000#32,
   Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName 1))))
     [Convert.hole, funopWax .sqrt Convert.hole])]
-- A block keeps its body's prefix inside, so the block itself has no prefix.
#guard (ETree.block (.float .f32) sqT).pw.1 == []
-- An `if`'s condition passes its prefix up; its branches keep theirs inside.
#guard (ETree.ite (.float .f32) (.fcmp .f32 .lt (.local 0) sqT) sqT (.local 1)).pw.1 ==
  [(ETree.local 0).wax, floatWax .f32 0x40800000#32]
def eqzPre : List (String × EFn) :=
  [("a", (([], .int .i32), .eqz .i32 (.bin .i32 .add (.int .i32 1) (.int .i32 2))))]
#guard typesOk eqzPre
-- A prefix through `eqz` matches production.
def eqzHoist : List (String × EFn) :=
  [("a", (([.float .f32], .int .i32), .eqz .i32 (.fcmp .f32 .lt (.local 0) (.funop .f32 .sqrt l4))))]
#guard typesOk eqzHoist && decompilesOk eqzHoist && validates eqzHoist
#guard onlyBody eqzHoist ==
  some [(ETree.local 0).wax, floatWax .f32 0x40800000#32,
    eqzWax (fcmpWax .lt Convert.hole (funopWax .sqrt Convert.hole))]
-- Declared locals: the declarations come first, the partition reads parameters then locals.
def localsAll : List (String × EFnL) :=
  [("a", ⟨([.int .i32, .float .f64], .float .f64), [.int .i64, .float .f64],
     .fbin .f64 .add (.local 3) (.local 1)⟩),
   ("b", ⟨([], .int .i32), [.int .i32], .bin .i32 .add (.local 0) (.int .i32 1)⟩),
   ("c", ⟨([.float .f32], .float .f32), [.float .f32, .float .f32],
     .fbin .f32 .mul (.local 2) (.funop .f32 .sqrt l4)⟩)]
def decompilesOkL (fs : List (String × EFnL)) : Bool :=
  match Convert.decompile (etreesModL fs) with
  | .ok a => a == etreesAstL fs
  | .error _ => false
def validatesL (fs : List (String × EFnL)) : Bool :=
  (Silmaril.Wasm.Validation.validate? (etreesModL fs)).isSome
#guard typesOkL localsAll && decompilesOkL localsAll && validatesL localsAll
-- The partition, on the first function: index 1 is a parameter, 3 the second declared local.
#guard localTy? [.int .i32, .float .f64] [.int .i64, .float .f64] 1 == some (.float .f64)
#guard localTy? [.int .i32, .float .f64] [.int .i64, .float .f64] 3 == some (.float .f64)
#guard localTy? [.int .i32, .float .f64] [.int .i64, .float .f64] 2 == some (.int .i64)
#guard localTy? [.int .i32, .float .f64] [.int .i64, .float .f64] 4 == none
-- Out of range (index `np + nl`) and wrong-typed locals are ill-typed and rejected.
def localsOut : List (String × EFnL) := [("a", ⟨([.int .i32], .int .i32), [.int .i32], .local 2⟩)]
def localsWrong : List (String × EFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [.int .i64], .bin .i32 .add (.local 0) (.local 1)⟩)]
#guard [localsOut, localsWrong].all fun fs => !typesOkL fs && !validatesL fs

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ETreesTests
