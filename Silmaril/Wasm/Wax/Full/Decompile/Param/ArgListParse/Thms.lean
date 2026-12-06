module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamArgListParse

/-! # Argument-list and call cursors for production `Parse`

These are cursor lemmas over production `Parse.argList` and `Parse.expr`. Each holds at any
cursor, for any suffix and any token locations, under an explicit fuel bound.

* `argList_nil`, `argList_seq`: `argList` reads `)` alone, or a whole `ArgSeq` (a non-empty run
  of plain, comma-separated arguments) and its `)`. The arguments are any expressions that
  production `expr` reads, so these lemmas compose with every other expression cursor.
* `expr_call`: an identifier callee `f`, `(`, any `argList` result, then a level-zero stop
  (`Stops 0`: `;`, `)`, `]`, `}`, `,`), as a whole `expr` of kind `.call`.
* Instances: `expr_call_nil` (`f()`) and `expr_call_idents` (`f(x, y, …)`), relocated to the
  decompiler's call shape.

This is parsing only. It makes no claim about lowering, elaboration or a module round trip.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Production `argList` reads an empty argument list: `)`. -/
theorem argList_nil {ts : Array LToken} {n i : Nat} {r : List Token}
    (h : (KL ts).drop i = .rparen :: r) :
    frun (argList ts (n + 1)) i = .ok ([], i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_argList_nil h

/-- Production `argList` reads a non-empty run of plain arguments, then its `)`. -/
theorem argList_seq {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)}
    (hs : ArgSeq ts n i es j) :
    frun (argList ts (n + 1)) i = .ok (es, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_argList hs

/-- An identifier callee, `(`, any `argList` result, then a level-zero stop, as a whole
`expr`. -/
theorem expr_call {ts : Array LToken} {n mp i j : Nat} {x : String} {u : Token}
    {r r' : List Token} {args : List (Instr Loc)}
    (h : (KL ts).drop i = .ident x :: .lparen :: r)
    (ha : frun (argList ts n) (i + 2) = .ok (args, j))
    (hj : (KL ts).drop j = u :: r') (hu : Stops 0 u) :
    ∃ l l', frun (expr ts (n + 2) mp false) i =
      .ok ((mkI (.call (mkI (.get ⟨x, l⟩) l) args) l', .call), j) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_call h ha hj hu

/-- Comma-separated identifier arguments before `)` form an `ArgSeq`, relocating to the
decompiler's local reads. -/
theorem argSeq_idents {ts : Array LToken} {m : Nat} (x : String) (xs : List String) (i : Nat)
    (r : List Token) (h : (KL ts).drop i = identArgKinds (x :: xs) ++ .rparen :: r) :
    ∃ es, ArgSeq ts (m + 2) i es (i + (identArgKinds (x :: xs)).length) ∧
      es.map (relocInstr Loc.dummy) =
        (x :: xs).map (fun y => Convert.mk (.get (Convert.ident y))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.argSeq_idents x xs i r h

/-- `f()`, then a level-zero stop. -/
theorem expr_call_nil {ts : Array LToken} {m mp i : Nat} {f : String} {u : Token}
    {r : List Token} (h : (KL ts).drop i = .ident f :: .lparen :: .rparen :: u :: r)
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (m + 3) mp false) i = .ok ((e, .call), i + 3) ∧
      relocInstr Loc.dummy e = Convert.mk (.call (Convert.mk (.get (Convert.ident f))) []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_call_nil h hu

/-- `f(x, y, …)`, then a level-zero stop. -/
theorem expr_call_idents {ts : Array LToken} {m mp i : Nat} {f x : String} {xs : List String}
    {u : Token} {r : List Token}
    (h : (KL ts).drop i = .ident f :: .lparen :: (identArgKinds (x :: xs) ++ .rparen :: u :: r))
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (m + 5) mp false) i =
        .ok ((e, .call), i + 2 + (identArgKinds (x :: xs)).length + 1) ∧
      relocInstr Loc.dummy e = Convert.mk (.call (Convert.mk (.get (Convert.ident f)))
        ((x :: xs).map (fun y => Convert.mk (.get (Convert.ident y))))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_call_idents h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse
