module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFnBodyRoundTrip

/-! # Function fields with statement-list bodies in the end-to-end source round trip

This adds **defined functions with recursive, multi-statement bodies** to the field-level source
round trip (#9422). Production `Render.render`, then the production lexer, then `parseString`
(that is, `parseBytes` on the UTF-8) give back the module, up to locations. Through
`FieldRoundTrip.parseString_render_fields`, these fields compose with every other `FieldRT` field,
so a module may hold any number of functions, each with any number of statements.

## The statement interface

`StmtRT s` (`Defs`) is what one body statement must provide:
* production `Render.stmts 1 [s.wax]` prints `    s.text;\n`;
* `StmtLex`: the text lexes as `s.kinds` before `;`, starts with a non-space and is ASCII;
* a genuine size bound, `s.fuel ≤ 64 * (s.kinds.length + 1)`;
* `StmtCursor`: at every statement fuel `n ≥ s.fuel`, `s.kinds ++ [;]` extends any following
  `BlkSeq` by one statement relocating to `s.wax`.

There is no caller fuel anywhere. The fuel inside a cursor is a lower bound, linear in the
statement's own token count. The module theorem gives the parser its fuel from the input size.

Two families are proved, for **every** tree:
* `stmtRT_b t e`: a `BTree` expression statement (parameters, all integer binary operators, value
  blocks `do T { … }` nested anywhere, rotations as `a.rotl(b)`), at `i32` or `i64`;
* `stmtRT_i c a b`: the result-valued `if C => i32 { A; } else { B; }` over `BTree` parts.

## The function field

* `fieldRT_fn`: the full `FieldRT` contract of
  `[#[export = "name"]] fn f: tn(x_0: T, x_1: T) -> T { s₁; …; sₖ; }`. It holds for:
  * any export name (escaped bytes included), or no export attribute;
  * any function name `f` with `IdentOk f ':'` and type use `tn` with `IdentOk tn '('`;
  * `T` either `i32` or `i64`;
  * **any non-empty list** of statements satisfying `StmtRT`.
* Its parts are `render_fn`, `textSeg_fn`, `fnSeg_ok` (cursor and size bound) and `ascii_fn`.
* `parseString_render_mixedFn`, `parseBytes_render_mixedFn`: any list of such functions,
  interleaved with any other `FieldRT` fields, round-trips. The other fields include type
  declarations, imports, and typed, untyped or exported literal globals.

## What "the same module" means

* **Locations.** The parsed module equals the rendered one after `relocModule Loc.dummy`.
  Every source location, every span and every location inside identifiers, attributes, parameters
  and instructions is erased. Nothing else is erased: names, attribute values, types and the
  instruction tree are equal.
* **Trivia.** The text is exactly the renderer's output:
  * four-space indentation, one statement per line, single spaces and newlines;
  * no comments, and no other whitespace.

  The lexer drops that whitespace as trivia. Nothing here is claimed about other layouts or
  about comments.
* **Bytes and strings.** `parseString s` is `parseBytes s.toUTF8` by definition. The rendered text
  is ASCII, so the bytes are the characters' codes.

## Coverage of the AST (text-level render → lex → parse)

Module fields that `Render.field` prints:
* `type_`: one function type, named or unnamed parameters, any result list (#9464, #9477).
  Recursion groups are rejected by the renderer.
* `import_`: a function with a type use, and a global (#9422). A function import with an inline
  signature, and the others, are not covered.
* `global`:
  * `i32`/`i64` literal initializers: typed, untyped, exported (#9438, #9442, #9482, #9488,
    #9495, #9500);
  * `f64` at the token level only.
* `func`:
  * this file: the two-parameter header with or without an export attribute, and non-empty bodies
    of the statement families above;
  * the exported constant `i32` function (#9444).

  Not covered:
  * other headers (other parameter lists or names, no type use, several results);
  * empty bodies (rendered `{}`);
  * body labels, and other attributes;
  * every other statement form.

`Render.field` rejects every other `ModuleField` constructor, so none of them has a source
round trip: `typeAlias`, `tag`, `memory`, `data`, `table`, `elem`, `importGroup`,
`moduleAnnotation`, `conditional`.

Instructions that `Render.desc` prints, at the text level:
* **covered:**
  * `get` (the parameters);
  * `int` (`i32`/`i64` literals, the `i64` one ascribed by `cast`);
  * `binOp` (all integer operators);
  * `structGet` and `call` (only as the rotation method `a.rotl(b)`);
  * `block` (unlabelled, value-typed);
  * `if_` (unlabelled, value-typed, explicit `else`);
  * `string` (only as an attribute value).
* **token level only:**
  * labelled `block`/`loop`/`if_` (#9506), untyped `if` without `else`, `loop`;
  * `let_` and `return_` (the `let x_2: T = e; return x_2;` body);
  * flat calls `f(x, …)` (lexed at module level, not yet a statement family here);
  * `float` (`f32`/`f64` literal modules).
* **not covered:** `hole`, `nop`, `unreachable`, `unOp` (other than a negative literal), other
  `cast`s, `select`, `set`, `tee`, the other `let_` forms, `br`, `brIf`, `brTable`, `sequence`, and
  calls or field reads other than the rotation method.

The remaining `InstrDesc` constructors are rejected by `Render.desc` (`unsupported`).

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-- **Every `BTree` expression statement** satisfies the statement contract. -/
theorem stmtRT_b (t : IntType) (e : BTree) : StmtRT (bStmt t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.stmtRT_b t e

/-- **The result-valued `if` over `BTree` parts** satisfies the statement contract. -/
theorem stmtRT_i (c a b : BTree) : StmtRT (iStmt c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.stmtRT_i c a b

/-- Production `Render.field` prints the function field as `fnText`. -/
theorem render_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hs : ∀ x ∈ s :: ss, StmtRT x) :
    Render.field (fnSeg exp f tn t s ss).target.desc = .ok (fnText exp f tn t s ss) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.render_fn exp f tn t s ss
    (fun x hx => (hs x hx).1)

/-- The rendered function field is a context-free lexer segment. -/
theorem textSeg_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtRT x) :
    TextSeg (fnText exp f tn t s ss) (fnToks exp f tn t s ss) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.textSeg_fn exp f tn t s ss hf htn
    (fun x hx => (hs x hx).2.1)

/-- The function field is a parser segment: a production `moduleField` cursor whose fuel is at
most `64` per token. -/
theorem fnSeg_ok (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hs : ∀ x ∈ s :: ss, StmtRT x) : (fnSeg exp f tn t s ss).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.fnSeg_ok exp f tn t s ss hs

/-- **The round-trip contract of the function field.** -/
theorem fieldRT_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtRT x) :
    FieldRT (fnSeg exp f tn t s ss) (fnText exp f tn t s ss) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.fieldRT_fn exp f tn t s ss hf htn hs

/-- **Modules with any number of these functions**, among any other round-trip fields,
round-trip through production render and `parseString`, up to locations. -/
theorem parseString_render_mixedFn (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ exp f tn t s ss, IdentOk f ':' = true ∧ IdentOk tn '(' = true ∧
        (∀ x ∈ s :: ss, StmtRT x) ∧ p = (fnSeg exp f tn t s ss, fnText exp f tn t s ss)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.parseString_render_mixedFn rts h

/-- The same, stated for `parseBytes` on the rendered text's UTF-8 bytes. -/
theorem parseBytes_render_mixedFn (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ exp f tn t s ss, IdentOk f ':' = true ∧ IdentOk tn '(' = true ∧
        (∀ x ∈ s :: ss, StmtRT x) ∧ p = (fnSeg exp f tn t s ss, fnText exp f tn t s ss)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  parseString_render_mixedFn rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
