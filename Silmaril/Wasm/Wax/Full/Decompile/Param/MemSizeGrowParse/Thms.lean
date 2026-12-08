module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemSizeGrowParse

@[expose] public section

/-! # Parsing the rendered size and growth module

The source grammar is independent of the memory lookups. Production decompilation
also needs valid memory declarations and width-compatible indices. No theorem assumes
that the generated text tokenizes or parses. Relocation erases source locations.

`MemSizeGrowCompile` proves that `RoundTrip.compileCore` recovers the Core module
from this located parse. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open MemSizeGrow Silmaril.Wasm.Wax.Full.Parse

/-- The expression consumes exactly the generated tokens and leaves the enclosing
right parenthesis or semicolon in place. Its token count suffices at every depth. -/
theorem expr_cursor {ts : Array LToken} (e : Chain) {n i : Nat} {u : Token} {r : List Token}
    (hn : (kinds e).length ≤ n) (h : (KL ts).drop i = kinds e ++ u :: r)
    (hu : u = .rparen ∨ u = .semi) :
    ∃ y, frun (expr ts n 0 false) i = .ok ((y, .call), i + (kinds e).length) ∧
      relocInstr Loc.dummy y = e.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.expr_cursor e hn h hu

/-- The zero-parameter function field parses before any suffix. The five additional
steps account for the statement, statement list, definition and module field. -/
theorem fn_cursor (a : Wasm.AddrType) (e : Chain) :
    FieldSeqParse.FieldCursor (fnKinds a e) ((kinds e).length + 5) (fnDecl a e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.fn_cursor a e

/-- The production parser reads the whole generated text, up to locations.
This syntax statement also applies to ill-typed chains. -/
theorem parse_source (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    ∃ p, parseString (source ms a e) = .ok p ∧ relocModule Loc.dummy p = ast ms a e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.parse_source ms a e

/-- The module and every input that decodes to it yield the same AST and source.
The production source prefix returns the parsed module. The decoder premise selects
the input module and imposes no canonical encoding requirement. -/
theorem source_prefix (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) :
    ∃ p, RoundTrip.sourcePrefix (core ms a e) = .ok p ∧
      Render.render (ast ms a e) = .ok (source ms a e) ∧
      parseString (source ms a e) = .ok p ∧ relocModule Loc.dummy p = ast ms a e ∧
      ∀ b, Wasm.Binary.Core.Decode.decodeModule b = .ok (core ms a e) →
        Convert.decompileBytes b = .ok (ast ms a e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.source_prefix ms a e hv ht

/-- The plain writer's bytes pass through the production decompiler, renderer and parser. -/
theorem writer_source (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) (hb : Fits ms e) :
    ∃ p, Convert.decompileBytes ⟨(fileBytes ms a e).toArray⟩ = .ok (ast ms a e) ∧
      Render.render (ast ms a e) = .ok (source ms a e) ∧
      parseString (source ms a e) = .ok p ∧ relocModule Loc.dummy p = ast ms a e := by
  obtain ⟨p, _, hr, hp, hw, read⟩ := source_prefix ms a e hv ht
  obtain ⟨_, _, _, hd, _⟩ := bytes_output ms a e hv ht hb
  exact ⟨p, read _ hd, hr, hp, hw⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse
