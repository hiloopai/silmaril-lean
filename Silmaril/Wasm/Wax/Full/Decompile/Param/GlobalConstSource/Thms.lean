module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstSource

@[expose] public section

/-! # Render and the parser boundary for the immutable `i32` constant-global module

**Proved.** `render_gConstAst`: for every `b`, production `Render.render (gConstAst b)` is
exactly `gConstText b`.

**The two remaining stages are separate interfaces**, following the repository's `Task`
convention. Neither is assumed true; the composition takes them as hypotheses.
* `Task.lexGConst b`: production `lex (gConstText b)` is `gConstToks …`. This is the lexer
  lane's interface, shared with the `LexInt` owner (see #8581).
* `Task.parseGConst b`: production `parseTokens (gConstToks …)` returns some `p` that is
  `SameUpToLoc` `gConstAst b`. This is the parser-boundary lemma still to be proved.

`Tests` checks both executably for several literals. `sourcePrefix_gConstI32_of` composes them:
given both interfaces, the production source prefix (`Convert.decompile`, `Render.render`,
`parseString`) of `gConstI32 b` returns a module `SameUpToLoc` `gConstAst b`. The result is stated
with `SameUpToLoc` only; no relocation equality is assumed. There is no lowering, no
compile-back, and no general globals profile. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Render equation**, every literal. -/
theorem render_gConstAst (b : BitVec 32) : Render.render (gConstAst b) = .ok (gConstText b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.render_gConstAst b

/-- The lexer interface: production `lex` of the rendered text is the shared token stream. -/
def Task.lexGConst (b : BitVec 32) : Prop :=
  lex (gConstText b).toUTF8 = .ok (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs))

/-- The parser interface: production `parseTokens` reads the token stream back up to locations. -/
def Task.parseGConst (b : BitVec 32) : Prop :=
  ∃ p, parseTokens (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) = .ok p ∧
    SameUpToLoc p (gConstAst b)

/-- **The production source prefix, given the two interfaces.** -/
theorem sourcePrefix_gConstI32_of (b : BitVec 32) (hlex : Task.lexGConst b)
    (hparse : Task.parseGConst b) :
    ∃ p, RoundTrip.sourcePrefix (gConstI32 b) = .ok p ∧ SameUpToLoc p (gConstAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.sourcePrefix_of b hlex hparse

end Silmaril.Wasm.Wax.Full.Decompile.Param
