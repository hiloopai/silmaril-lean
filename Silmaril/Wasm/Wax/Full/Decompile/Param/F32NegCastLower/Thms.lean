module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32NegCastLower

/-! # Lowering the typed negated `f32` ascription

**What production lowering does with the sign.** In `Lower.lowerDescWith`, `neg` applied directly
to a `.float n` literal is folded into the constant: the dispatcher emits the single instruction
`.const (.f32 ("-" ++ n))`. It does not emit `f32.const n` followed by `f32.neg`, which is the
`negCode` path and is taken only when the operand is not a literal. For `f32` there is no
`negFits` guard: the `fits` test is `true` at every float type.

* `lowerAt_negFloat_f32`: that fold, for any lanes, typing and state. The premises are empty
  hints on the negation and the typing giving the literal the value type `f32`.
* `lowerAt_f32NegCast` (fuel `n + 2`), `lowerWith_f32NegCast`: the typed `(-s : f32)` node, as
  `F32NegCastDispatch.elabWith_f32NegCast` produces it, lowers to `[.const (.f32 ("-" ++ s))]`,
  with the state unchanged. The premises are empty `hl`/`hc` and the `valType?` premise, which
  `F32CastLower.valType_f32CastStore` discharges for the elaborated store.
* `elabWith_lowerWith_f32NegCast_bits`: for every `b : BitVec 32`, the node
  `(-floatMag 8 23 b.toNat : f32)` elaborates from the `[f32]` entry store. Its output, typed by
  its own store, lowers to `[.const (.f32 ("-" ++ floatMag 8 23 b.toNat))]`, assuming empty
  hints.

**Exact text, not bits.** The results equate instruction *spellings*: the lowered constant's
text is `"-"` followed by the decompiler's magnitude text. Nothing here claims that this text
reads back as the bits of `b`, or that it equals `f32.const mag; f32.neg` as values. The two
coincide under the IEEE sign-flip semantics, NaN payloads included, but that equivalence is not
proved here. Parsing is not covered either.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch

theorem lowerAt_negFloat_f32 (lanes : List Lower.LowerLane) (n : Nat) (T : Typing)
    (st : Lower.LState) (s : String) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : T.valType? (.mk (.float s) ai hi) = some .f32) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.unOp op (.mk (.float s) ai hi)) a h)).run T).run st =
      .ok ([.const (.f32 ("-" ++ s))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.lowerAt_negFloat_f32
    lanes n T st s op a ai h hi hop hh hT

theorem lowerAt_f32NegCast (lanes : List Lower.LowerLane) (n : Nat) (T : Typing)
    (st : Lower.LState) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints)
    (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], li⟩ hi) = some .f32) :
    ((Lower.lowerAt lanes (n + 2)
      (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
        (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 ("-" ++ s))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.lowerAt_f32NegCast
    lanes n T st s li hi lop lo hl lc hc hhl hhc hT

theorem lowerWith_f32NegCast (lanes : List Lower.LowerLane) (T : Typing)
    (st : Lower.LState) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints)
    (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], li⟩ hi) = some .f32) :
    ((Lower.lowerWith lanes
      (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
        (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 ("-" ++ s))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.lowerWith_f32NegCast
    lanes T st s li hi lop lo hl lc hc hhl hhc hT

theorem elabWith_lowerWith_f32NegCast_bits (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints)
    (lc : Loc) (hc : Hints)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] })
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true) :
    ∃ j st', ((elabWith (configWith refs false)
        (f32NegCastAt (Decompile.Param.floatMag 8 23 b.toNat) li hi lop lo hl lc hc)).run env).run
          st = .ok (j, st') ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 ("-" ++ Decompile.Param.floatMag 8 23 b.toNat))], lst) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastLower.elabWith_lowerWith_f32NegCast_bits
    refs lanes env st info lst b li hi lop lo hl lc hc hs hhl hhc

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastLower
