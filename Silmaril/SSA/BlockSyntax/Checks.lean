module

public import Silmaril.SSA.BlockSyntax.Thms

/-! # Client extensions, hygiene, scoping and intrinsic typing checks -/

namespace Silmaril.SSA.BlockSyntax

open Silmaril.MLIR.Arith (Width Block)
open _root_.SSA (Sig Tm)

variable (w : Width) (S : Sig) (A B : S.Ty)

/-- A dialect can implement a new operation as an ordinary Lean function. -/
private def twice {Γ w r} (x : Silmaril.MLIR.Arith.Var Γ w) : Scalar.backend.Op Γ [w] r :=
  Scalar.addi x x

-- A custom surface operation can expand into that function.
local macro "double!" x:ssaName : ssaOp => `(ssaOp| twice($x))

example : (ssa%[Scalar.backend] {
    ^entry(%x : w) : w =>
      %y = double! %x : w;
      yield %y
  }) = Block.letOp (.binary .addi .here .here) (.yield .here) := rfl

-- Caller and generated temporary can have the same printed name.
local macro "save%" v:ident "at" ty:term:max : term => do
  let arg ← `(ssaName| %$v:ident)
  `(ssa%[Scalar.backend] {
    ^entry($arg:ssaName : $ty) : $ty =>
      %x = Scalar.addi($arg:ssaName, $arg:ssaName) : $ty;
      yield $arg:ssaName
  })

example : save% x at w = Block.letOp (.binary .addi .here .here) (.yield (.there .here)) := rfl

example (v : BitVec w.val) :
    (ssa%[Scalar.backend] { ^entry() : w => %v = (Scalar.constant v)() : w; yield %v }) =
      Block.letOp (.constant v) (.yield .here) := rfl

example :
    (ssa%[Iter.backend S .imp] {
      ^entry(%seed : A, %stop : B) : B =>
        %v = Iter.loop(%seed) region { ^body(%s : A) : .sum B A => finish Iter.exit(%stop) } : B;
        yield %v
    }) = Tm.let_ (.iter (.var .z) (.inl (.var (.s (.s .z))))) (.var .z) := rfl

/-- error: duplicate SSA value '%x' -/
#guard_msgs in
example : Block [w, w] w := ssa%[Scalar.backend] { ^entry(%x : w, %x : w) : w => yield %x }

/-- error: duplicate SSA value '%x' -/
#guard_msgs in
example : Block [w] w := ssa%[Scalar.backend] {
  ^entry(%x : w) : w => %x = Scalar.addi(%x, %x) : w; yield %x
}

/-- error: unknown SSA value '%later' -/
#guard_msgs in
example : Block [w] w := ssa%[Scalar.backend] {
  ^entry(%x : w) : w => %later = Scalar.addi(%x, %later) : w; yield %later
}

/-- error: unknown SSA value '%outside' -/
#guard_msgs in
example : Block [w] w := ssa%[Scalar.backend] {
  ^entry(%outside : w) : w =>
    %v = Scalar.apply(%outside) isolated { ^body(%arg : w) : w => yield %outside } : w;
    yield %v
}

/-- error: unknown SSA value '%arg' -/
#guard_msgs in
example : Block [w] w := ssa%[Scalar.backend] {
  ^entry(%x : w) : w =>
    %v = Scalar.apply(%x) isolated { ^body(%arg : w) : w => yield %arg } : w;
    yield %arg
}

/-- error: unknown SSA value '%leftArg' -/
#guard_msgs in
example : Tm S .pure [.sum A B] A := ssa%[Iter.backend S .pure] {
  ^entry(%s : .sum A B) : A =>
    %v = Iter.cases(%s) region { ^l(%leftArg : A) : A => yield %leftArg }
      region { ^r(%rightArg : B) : A => yield %leftArg } : A;
    yield %v
}

/-- error: unknown SSA value '%w' -/
#guard_msgs in
example : Block [] w := ssa%[Scalar.backend] { ^entry() : w => yield %w }

-- Rejections by the host type checker. The syntax supplies no casts.
variable (v : Width) (f : S.EOp)

#guard_msgs (drop info) in
#check_failure ssa%[Scalar.backend] {
  ^entry(%a : w, %b : v) : w => %r = Scalar.addi(%a, %b) : w; yield %r
}

#guard_msgs (drop info) in
#check_failure ssa%[Scalar.backend] {
  ^entry(%x : w) : w => %unused = Scalar.addi(%x, %x) : v; yield %x
}

#guard_msgs (drop info) in
#check_failure ssa%[Scalar.backend] {
  ^entry(%x : w) : w =>
    %v = Scalar.apply(%x) region { ^body(%arg : w) : w => yield %arg } : w;
    yield %v
}

#guard_msgs (drop info) in
#check_failure ssa%[Iter.backend S .pure] {
  ^entry(%x : S.esrc f) : S.etrg f => %y = (Iter.eop f)(%x) : S.etrg f; yield %y
}

end Silmaril.SSA.BlockSyntax
