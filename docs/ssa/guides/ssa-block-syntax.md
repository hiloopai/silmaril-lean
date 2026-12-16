# Write typed SSA blocks in Lean

Use `ssa%` to name operands, bind operation results and nest single-block
regions. The result is an ordinary term in the backend's existing language.
There is no intermediate untyped program. **Neel Krishnaswami** wrote the
λ_iter calculus used below. The quotation, adapters and client proofs are
new Silmaril work.

For contracts, thread operations and ownership proofs, see the
[Hoare and CSL notation guide](ssa-hoare-syntax.md).

## Scalar arithmetic

```lean
import Silmaril.SSA.BlockSyntax.Scalar
open Silmaril.SSA.BlockSyntax
open Silmaril.MLIR.Arith (Block Width)

def twice (w : Width) : Block [w] w := ssa%[Scalar.backend] {
  ^entry(%x : w) : w =>
    %y = Scalar.addi(%x, %x) : w;
    yield %y
}

example (w : Width) (v : BitVec w.val) :
    (twice w).denote (.cons v .nil) = v + v := rfl
```

`Width` is a positive bit width. The operations have modular semantics.
The equality follows by reducing the native block evaluator.
[Examples.squareSum](../../../Silmaril/SSA/BlockSyntax/Examples.lean) passes
a sum into an `isolated` body that squares its argument.

## Captures and multiple results

```lean
import Silmaril.SSA.BlockSyntax.Iter
open Silmaril.SSA.BlockSyntax

def choose (S : SSA.Sig) (A B : S.Ty) :
    SSA.Tm S .pure [.sum A B, A] A := ssa%[Iter.backend S .pure] {
  ^entry(%s : .sum A B, %default : A) : A =>
    %v = Iter.cases(%s)
      region { ^left(%arg : A) : A => yield %arg }
      region { ^right(%arg : B) : A => yield %default } : A;
    yield %v
}
```

The right arm captures the second entry argument. Both arms can use
`%arg` because neither sees the other's locals. `region` appends the
enclosing context after the block parameters. `isolated` starts with
only the block parameters. A block label such as `^left` is descriptive.
It cannot be used as a jump target.

| Form | Meaning |
| --- | --- |
| `%v = f(%x, %y) : T;` | Bind one result for the rest of this block. |
| `(%a : A, %b : B) = f(%p);` | Bind several results in written order. |
| `() = f(%x);` | Pass the unchanged context to the continuation. |
| `(f k)(%x)` | Supply an ordinary Lean parameter before SSA operands. |
| `yield %x` | Use the backend's default terminator. |
| `finish f(%x)` | Build a terminator directly, without a continuation. |

An empty argument list is `()`. Operands precede regions. Each operation
sees earlier bindings, never its own results. Names retain Lean macro
scopes. Duplicate visible values, forward references and escaped locals
are errors. Lean variables and SSA values are separate. An ordinary term
such as `k` is elaborated by Lean, even inside an isolated block.

The first written parameter or result has index zero. A new group of
results goes before all earlier bindings. `Iter.split` renames the
continuation to match λ_iter's reversed `letpair` order.
[Examples.swap_eq](../../../Silmaril/SSA/BlockSyntax/Thms.lean) checks the
expansion for different component types. `Iter.eop` and `Iter.loop`
require `.imp`. The loop body returns a sum, using `finish Iter.exit(%v)`
or `finish Iter.again(%state)`.

## Add an operation

An operation name resolves in Lean. A new operation can be just a function.
To give it custom spelling, extend the `ssaOp` syntax category with a
macro that expands into an operation application.

```lean
import Silmaril.SSA.BlockSyntax.Scalar
open Silmaril.SSA.BlockSyntax
open Silmaril.MLIR.Arith (Var Width Block)

def squareOp {Γ w r} (x : Var Γ w) : Scalar.backend.Op Γ [w] r :=
  Scalar.muli x x

local macro "square!" x:ssaName : ssaOp => `(ssaOp| squareOp($x))

example (w : Width) :
    (ssa%[Scalar.backend] {
      ^entry(%x : w) : w => %v = square! %x : w; yield %v
    }) = Block.letOp (.binary .muli .here .here) (.yield .here) := rfl
```

## Add a backend

Import [BlockSyntax.Defs](../../../Silmaril/SSA/BlockSyntax/Defs.lean).
Use `open scoped Silmaril.SSA.BlockSyntax` to enable the quotation
without opening operation names. Implement
[Backend](../../../Silmaril/SSA/BlockSyntax/Backend.lean) with a type of sorts,
typed references and code. Supply the newest reference, weakening by one
binding, and the default yield. After consuming operands and nested blocks,
a builder has type

```text
b.Op Γ results R = b.Code (results ++ Γ) R → b.Code Γ R
```

Lean checks the input and output types, including unused results, to the
extent enforced by the backend's indices. The interface gives no semantic
laws to a builder. For example, its type alone cannot require it to run
the continuation exactly once. Prove the desired equation or Hoare
judgment about the resulting code.

## Scope and sources

- [Scalar](../../../Silmaril/SSA/BlockSyntax/Scalar.lean) constructs
  Silmaril's scalar MLIR-style `Block`. It covers constants, addition,
  subtraction, multiplication and isolated application.
- [Iter](../../../Silmaril/SSA/BlockSyntax/Iter.lean) constructs
  Krishnaswami's `SSA.Tm`. See *ssa-v2*, `lean/SSA/Iter/Syntax.lean`
  at `80df7eaef18731316a51ccf036a32b6eb662b033`, and the
  [public notice](../../../NOTICES/KrishnaswamiSSA/README.md). For named
  expression and label syntax, see the existing
  [LabelSyntax guide](ssa-label-syntax.md).
- The surface takes inspiration from [VeIR's MLIR parser at
  `c5e6a352`](https://github.com/opencompl/veir/blob/c5e6a352e961df0fc4a418adee92f9716be15c4e/Veir/Parser/MlirParser.lean),
  especially its block parameters and nested scopes. VeIR can defer
  forward references to verification. These quotations resolve references
  immediately. They neither parse MLIR files nor depend on VeIR code.
  CFGs, dominance between blocks and frontend correctness are outside
  this interface.

## Check the examples

[Thms](../../../Silmaril/SSA/BlockSyntax/Thms.lean) exports both clients
and their equations. [Checks](../../../Silmaril/SSA/BlockSyntax/Checks.lean)
also exercises extensions, hygiene and expected rejections.

```sh
m=Silmaril.SSA.BlockSyntax.Checks
lake build --wfail +$m
make check CHECK_TARGETS=+$m
lake env leanchecker --fresh $m
```
