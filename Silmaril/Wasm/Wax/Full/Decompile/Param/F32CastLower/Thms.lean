module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32CastLower

/-! # Lowering the typed direct `f32` ascription

The typed node is `(s : f32)` as `F32CastDispatch.elabWith_f32Cast` produces it: the literal on
cell `1` at `lo`/`hl`, under the ascription on cell `2` at `lc`/`hc`. The lowering lanes,
typing and lowering state are arbitrary.

* `lowerAt_f32Cast`, `lowerWith_f32Cast`: production `Lower.lowerAt` at any fuel `n + 2`, and
  `Lower.lowerWith`, give `[.const (.f32 s)]` and leave the state unchanged. The premises:
  `hl` and `hc` are empty, and the typing gives the literal the value type `f32`. These compose
  `lowerAt_ascribed` (`LowerLitI64`) with `lowerAt_float_f32` (`FloatCompile`).
* `valType_f32CastStore`: the typing over the elaborated store `f32CastStore` gives that
  value type, for any `TypeInfo`.
* `elabWith_lowerWith_f32Cast`: the two steps together. The `f32CastAt` source node elaborates
  under the premises of `elabWith_f32Cast`: the classifier premise and the one-root `[f32]` entry
  store. Its output, typed by its own store, then lowers to `[.const (.f32 s)]`.

**Not covered:** the spelling `s` is passed through unchanged, with no claim about the `f32`
value it denotes. Also not covered: the negated spelling, module and function-level
composition, and parsing.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

theorem lowerAt_f32Cast (lanes : List Lower.LowerLane) (n : Nat) (T : Typing)
    (st : Lower.LState) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], lo⟩ hl) = some .f32) :
    ((Lower.lowerAt lanes (n + 2)
      (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 s)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastLower.lowerAt_f32Cast
    lanes n T st s lo hl lc hc hhl hhc hT

theorem lowerWith_f32Cast (lanes : List Lower.LowerLane) (T : Typing)
    (st : Lower.LState) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], lo⟩ hl) = some .f32) :
    ((Lower.lowerWith lanes
      (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 s)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastLower.lowerWith_f32Cast
    lanes T st s lo hl lc hc hhl hhc hT

theorem valType_f32CastStore (info : TypeInfo) (s : String) (lo : Loc) (hl : Hints) :
    ({ store := f32CastStore, info := info } : Typing).valType?
      (.mk (.float s) ⟨#[1], lo⟩ hl) = some .f32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastLower.valType_f32CastStore info s lo hl

theorem elabWith_lowerWith_f32Cast (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] })
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true) :
    ∃ j st', ((elabWith (configWith refs false) (f32CastAt s lo hl lc hc)).run env).run st =
        .ok (j, st') ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 s)], lst) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32CastLower.elabWith_lowerWith_f32Cast
    refs lanes env st info lst s lo hl lc hc ht hs hhl hhc

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastLower
