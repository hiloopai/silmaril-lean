module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWat

/-! # Structured `i32` bodies, printed by Wax's native printer and read back

For every `STree` — value blocks and value `if`s **nested arbitrarily**, with operators and
parameter leaves — Wax's production native printer and production WAT reader agree on the
explicit lowered body `stTcode e`:

* **The read-back** (`textCore_renderModule_st`). `Wat.renderModule .plain` prints the
  single-function module around `stTcode e`, and `CoreWat.textCore` reads the text back as
  `treeMod .i32 (stCode e)`. The only hypothesis is `stNest e ≤ 29`.

  `29` is a **sufficient** bound on the production printer's width and indentation. It is not a
  necessary cutoff and not a parser fuel cutoff. Block and `if` branch bodies are indented one
  level each, and the merged flat-line lemmas guarantee that every line fits `Wat.margin` up to
  depth `30` (`instrsLines_st`). Deeper trees may still print and read back; this theorem just
  does not cover them. The reader needs no depth bound at all (`expr_st`).
* **The lines** (`instrsLines_st`). Production `Wat.instrsLines d` prints the body as `stLines d e`
  when `d + stNest e ≤ 30`.
* **The reader** (`stcursor`, `expr_st`). Production `Source.exprFuel?` reads `stToks e ++ rest`
  as `stCode e`, then `rest`, in every context naming the parameters. It needs fuel at least the
  token count and a `rest` that does not start with `$id`. `Source.expr?` reads `stToks e` as
  `stCode e` at **its own budget**, so there is no fuel premise. The proof is by structural
  induction on the tree. Block and `if` bodies are scanned by `ssplit_balanced` over
  `SBalanced`, which admits nested `if … else … end` groups.
* **Pre-layout and hints** (`nestFixed_st`, `syntaxTypeHints_st`). The body is `NestFixed`, and
  its tokens give no signature hint.

The model (`STree`, `stTcode`, `stCode`) is the shared, language-neutral `Param/STree/Defs`. The
lowering model `stTcode` is explicit. This file says nothing about production lowering (`Lower`),
the binary writer, validation or semantics. The domain is all-`i32`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

/-- **The reader's scan passes over an `SBalanced` run whole**, at any depth. -/
theorem ssplit_balanced (s : Bool) {body : List SExp} (hb : SBalanced body) (d : Nat)
    (zs : List SExp) : Source.splitControl s d (body ++ zs) =
      (body ++ (Source.splitControl s d zs).1, (Source.splitControl s d zs).2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.ssplit_balanced s hb d zs

/-- A tree's tokens are `SBalanced`. -/
theorem sbalanced_st (e : STree) : SBalanced (stToks e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.sbalanced_st e

/-- **The cursor**, with explicit fuel and suffix conditions. -/
theorem stcursor (e : STree) (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (f : Nat)
    (rest : List SExp) (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hf : (stToks e).length ≤ f) :
    (Source.exprFuel? f I (stToks e ++ rest)).map Subtype.val =
      (Source.exprFuel? (f - (stCode e).length) I rest).map fun d => stCode e ++ d.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.stcursor e I h f rest hrest hf

/-- **The body read** at `Source.expr?`'s own budget. -/
theorem expr_st (e : STree) (J : IdCtx) (h : J.locals = [some "x_0", some "x_1"]) :
    (Source.expr? J (stToks e)).map Subtype.val = some (stCode e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.expr_st e J h

/-- **The lines** of the body at depth `d`, under the sufficient width bound
`d + stNest e ≤ 30`. -/
theorem instrsLines_st (e : STree) (d : Nat) (hd : d + stNest e ≤ 30) :
    Wat.instrsLines d (stTcode e) = .ok (stLines d e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.instrsLines_st e d hd

theorem nestFixed_st (e : STree) : NestFixed (stTcode e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.nestFixed_st e

theorem syntaxTypeHints_st (e : STree) (R : IdCtx) : Source.syntaxTypeHints R (stToks e) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.syntaxTypeHints_st e R

/-- **Wax's native rendering of a structured body reads back as its module.** `stNest e ≤ 29`
is a sufficient printer width/indentation bound, not a necessary or parser-fuel cutoff. -/
theorem textCore_renderModule_st (e : STree) (hw : stNest e ≤ 29) :
    ∃ txt, Wat.renderModule .plain (oneFuncLowered .i32 (stTcode e)) = .ok txt ∧
      CoreWat.textCore txt = some (treeMod .i32 (stCode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWat.textCore_renderModule_st e hw

end Silmaril.Wasm.Wax.Full.Decompile.Param
