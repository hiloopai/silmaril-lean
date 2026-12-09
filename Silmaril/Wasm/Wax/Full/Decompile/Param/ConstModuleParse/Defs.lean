module

public import Silmaril.Wasm.Wax.Full.Token.Defs

@[expose] public section

/-! # Body windows for the constant-module parser skeleton

A constant module is
```
type t_0 = fn() -> T;
#[export = "run"]
fn f_0: t_0() -> T {
    body;
}
```
followed by the end of file. The generic parse theorem (`ConstModuleParse.Thms`) takes the body as
a token window. It asks two things of the window:

* its first token is a `PlainHead`: `production statement` then reads the body as a plain
  expression statement;
* a parser hypothesis: production `expr` reads the window, before `;`, as the expected literal.

`PlainHead` lists the first tokens of the decompiler's constant bodies: `-` (a negated literal),
`(` (an ascribed literal), and the literal tokens `INT`, `FLOAT`, `inf` and `nan`. None of them
starts a keyword statement, an assignment or a block instruction.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A first token that production `statement` treats as the start of a plain expression. -/
def PlainHead (t : Token) : Prop :=
  t = .minus ∨ t = .lparen ∨ t = .inf ∨ t = .nan ∨ (∃ x, t = .int x) ∨ (∃ x, t = .float x)

/-- A non-empty body window with a `PlainHead` first token. -/
def BodyHead (body : List Token) : Prop :=
  ∃ t0 rest, body = t0 :: rest ∧ PlainHead t0

end Silmaril.Wasm.Wax.Full.Decompile.Param
