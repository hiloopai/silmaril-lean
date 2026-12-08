module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt.Thms

/-! # The mixed-module source round trip, for strings and bytes

This is the named composition theorem for the Wax source lane.

* **Modules (`parseString_render_module` / `parseBytes_render_module`).** Take any list of fields,
  each either:
  * a `FieldRT` field: function and global imports, type declarations, or typed, untyped or
    exported literal globals; or
  * a function field whose body is any non-empty mix of supported statements (`SupportedFn`).

  Production `Render.render` prints the module. Production `parseString` of the text, which is by
  definition `parseBytes` of its UTF-8, returns a module equal to the original after
  `relocModule Loc.dummy`.
* **The statement families (`stmtRT_supported`).** Every supported statement satisfies
  `StmtRT`, by the family theorems:
  * `stmtRT_b` (#9770): `BTree` statements;
  * `stmtRT_i` (#9770): the `if` statement;
  * `stmtRT_g` (#9789): generated statements;
  * `stmtRT_c` (#9809): nested calls;
  * `stmtRT_e` (#9850): composed operator/call expressions;
  * `stmtRT_ct`: constant trees with integer literal leaves.
* **One field (`fieldRT_supportedFn`).** A supported function field is a `FieldRT` field.

**No fuel premise.**
* Each statement's cursor fuel is bounded by its own token count. The bridges are proved
  (`StmtRT`'s size bound, `size_le_kinds`).
* The module parser takes its fuel from the input size (`FieldSeqParse.parseTokens_fieldSeq`).

**What "the same module" means.**
* **Locations:** every location is erased by `relocModule Loc.dummy`. Names, attribute values,
  types and instruction trees are equal.
* **Trivia:** only the renderer's own whitespace.
* **Not name resolution:** names are spelled and re-read, never checked for declaration, arity
  or type.

**Open for further families.** A new statement family joins by proving `StmtRT` for its
statements. It can be used through `FnBodyRoundTrip.parseString_render_mixedFn` directly, or added
as a disjunct of `SupportedStmt`; the theorem shapes stay the same.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

/-- **Every supported statement** satisfies the statement contract. -/
theorem stmtRT_supported {s : BodyStmt} (h : SupportedStmt s) : StmtRT s := by
  rcases h with ⟨t, e, rfl⟩ | ⟨c, a, b, rfl⟩ | ⟨t, g, rfl⟩ | ⟨g, rfl⟩ | ⟨e, rfl⟩ | ⟨t, c, rfl⟩
  · exact stmtRT_b t e
  · exact stmtRT_i c a b
  · exact GStmtFnRoundTrip.stmtRT_g t g
  · exact GenCallParse.stmtRT_c g
  · exact CExprParse.stmtRT_e e
  · exact CTreeStmt.stmtRT_ct t c

/-- **A supported function field** is a round-trip field. -/
theorem fieldRT_supportedFn {p : FieldSeg × String} (h : SupportedFn p) : FieldRT p.1 p.2 := by
  obtain ⟨exp, f, tn, t, s, ss, hf, htn, hs, rfl⟩ := h
  exact fieldRT_fn exp f tn t s ss hf htn (fun x hx => stmtRT_supported (hs x hx))

/-- **The mixed-module source round trip, for strings.** -/
theorem parseString_render_module (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨ SupportedFn p) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  parseString_render_fields rts (fun p hp => (h p hp).elim id fieldRT_supportedFn)

/-- **The mixed-module source round trip, for bytes**: production `parseBytes` on the UTF-8 of
the rendered text. -/
theorem parseBytes_render_module (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨ SupportedFn p) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) :=
  parseString_render_module rts h

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule
