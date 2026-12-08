module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeSource

/-! # Production source-module parsing for nested `STree` bodies

The shared STree induction already proves the expression cursor and the no-hint condition. These
statements expose the remaining production WAT parser composition on the exact Core code `stCode`.
The full Wax `RoundTrip.sourcePrefix` theorem still needs the separate AST decompile/render/parse
composition.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeSource

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Binaryen.Toolkit.Wat

/-- The production Wax source module parser returns the exact Core module for every `STree`. -/
theorem module_st (e : STree) :
    (Source.module? (oneFuncWaxTree .i32 (stToks e))).map Subtype.val =
      some (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeSource.module_st e

/-- The supported production parser returns the exact Core module for every `STree`. -/
theorem parseSupported_st (e : STree) :
    parseSupported? (oneFuncWaxTree .i32 (stToks e)) = some (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeSource.parseSupported_st e

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeSource
