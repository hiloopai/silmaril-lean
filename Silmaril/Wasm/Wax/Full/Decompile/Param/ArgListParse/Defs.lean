module

public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar

@[expose] public section

/-! # Argument-list cursors

Production `Parse.argList` reads a call's arguments after `(`, through the closing `)`.
`ArgSeq ts n i es j` says that, starting at cursor `i`, the token array `ts` holds a non-empty,
comma-separated run of plain arguments. Production `Parse.expr ts n 0 false` reads each one, and
they parse to `es`. The closing `)` sits at cursor `j`.

Each argument must:
* start with a token other than `)`;
* have a second token other than `:` (otherwise it is a labelled `l: e` argument);
* move the cursor forward.

A trailing comma before `)` is not part of `ArgSeq`. The decompiler never prints one.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- The first two tokens at `i` start a plain argument: not `)`, and not a label `x:` or `tag:`. -/
def PlainArgHead (ts : Array LToken) (i : Nat) : Prop :=
  ∃ t u r, (KL ts).drop i = t :: u :: r ∧ t ≠ .rparen ∧ u ≠ .colon

/-- A non-empty, comma-separated run of plain arguments from `i`, parsed to `es`, with `)` at
`j`. -/
def ArgSeq (ts : Array LToken) (n : Nat) : Nat → List (Instr Loc) → Nat → Prop
  | _, [], _ => False
  | i, [e], j => PlainArgHead ts i ∧ i < j ∧
      (∃ k, frun (expr ts n 0 false) i = .ok ((e, k), j)) ∧
      ∃ r, (KL ts).drop j = .rparen :: r
  | i, e :: e' :: es, j => PlainArgHead ts i ∧ ∃ q, i < q ∧
      (∃ k, frun (expr ts n 0 false) i = .ok ((e, k), q)) ∧
      (∃ r, (KL ts).drop q = .comma :: r) ∧ ArgSeq ts n (q + 1) (e' :: es) j

/-- The token kinds of comma-separated identifier arguments `x, y, …` (no closing `)`). -/
def identArgKinds : List String → List Token
  | [] => []
  | [x] => [.ident x]
  | x :: y :: xs => .ident x :: .comma :: identArgKinds (y :: xs)

end Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse
