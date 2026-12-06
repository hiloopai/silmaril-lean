module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse

@[expose] public section

/-! # Production precedence climbing reads every rendered operator tree back

Take any token array whose kinds, from position `i`, are `e.kinds p` followed by a token `u` that
stops an expression at level `p`, and then anything. Production `Parse.expr` at minimum level `p`
consumes exactly `e.kinds p` and returns `OpTree.wax e` up to locations. The returned kind is
`.plain` or `.call`, so `plainStatement` accepts the expression as a statement.

* **Locations are arbitrary**: only the token kinds are fixed.
* **The suffix is arbitrary**: only its first token `u` is constrained (`Stops p u`).
* **Fuel is explicit**: `n + 16 · e.size + 16`, for every `n`. This is the fuel `expr` must
  receive at the point where it is called. This theorem does not show that any enclosing grammar
  passes that much fuel down. Each caller must establish its own local fuel, as the field and
  module lemmas built on it do.

The token kinds are `OpTree.kinds`, a model of the renderer's output (see `OpTreeParse.Defs`).
This covers the expression grammar of that model: all fifteen integer
operators with their precedence levels and left associativity, parentheses exactly where the
renderer writes them, and rotations as the method calls `.rotl(…)` / `.rotr(…)`. A parenthesized
subexpression parses back to itself, with no wrapper node.

Not covered here:

* that production render followed by `lex` yields `e.kinds p`. That is a separate obligation;
  `OpTreeParse.Tests` checks it on samples;
* the statement, function field and module around the expression;
* lowering.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Expression parse-back at any location, explicit fuel**: production `expr` at level `p` reads
the kinds of `e` printed at `p`, up to a token that stops it, as `OpTree.wax e` up to locations. -/
theorem expr_opTree_kinds {ts : Array LToken} (e : OpTree) (n p : Nat) (u : Token)
    (r : List Token) (i : Nat)
    (h : (ts.toList.map (·.tok)).drop i = e.kinds p ++ u :: r) (hu : Stops p u) :
    ∃ x k, (Parse.expr ts (n + 16 * e.size + 16) p false).run i =
        .ok ((x, k), i + (e.kinds p).length) ∧ relocInstr Loc.dummy x = e.wax ∧
      (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse.frun_expr_tree e.size e (le_refl _) n p u r i
    h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param
