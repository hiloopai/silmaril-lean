module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32ParseLower

/-! # The parsed `f32` literal elaborates and lowers at its source locations

`F32ModuleParse.exprF32Lit` (#8770) parses the decompiled `f32` window `(±mag : f32)` to a node
`e`, but only *up to locations*: `relocInstr Loc.dummy e = Convert.floatLit .f32 b`. The
elaboration and lowering results (#9363, #9372, #9376, #9378) are stated for `f32CastAt` /
`f32NegCastAt` at arbitrary locations with empty hints. This topic joins the two.

* `reloc_f32CastAt_inv`, `reloc_f32NegCastAt_inv` (relocation): a node that relocates to the
  dummy-located `f32CastAt s` (resp. `f32NegCastAt s`) is that node at some locations. Its literal
  and cast hints are empty in the `Lower.Hints.isEmpty` sense, and the literal and its type are
  unchanged.
* `expr_elab_lower_f32` (the parse → elaborate → lower bridge): for every `b : BitVec 32`,
  wherever the window is followed by `;`, production `expr ts (n + 8) 0 false` parses `e`. Then,
  from the one-root `[f32]` entry store, production `elabWith (configWith refs false)` of that
  parsed `e`, at its actual source locations, gives the store `f32CastStore`. Production
  `Lower.lowerWith` emits exactly `[.const (.f32 (signedText neg mag))]`, and the resolver reads
  that text back as `b.toNat` (`floatBits_decompiled`, #8728). This holds for any `refs`, lanes,
  environment, `TypeInfo` and lowering state.

**Scope.** Expression level only, with the `[f32]` entry store as a hypothesis. Function and
module composition is the AST-level lane's (`F32BodyElab` / `F32LowerDriver`). No `f64`, no ETree
and no production parser, elaborator or lowering change. All results are read-only compositions.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL Silmaril.Wasm.Wax.Full.LexInt

/-- A node relocating to the dummy-located `(s : f32)` is `(s : f32)` at some locations, with
empty hints. -/
theorem reloc_f32CastAt_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e = f32CastAt s Loc.dummy {} Loc.dummy {}) :
    ∃ lo hl lc hc, e = f32CastAt s lo hl lc hc ∧
      Lower.Hints.isEmpty hl = true ∧ Lower.Hints.isEmpty hc = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLower.reloc_f32CastAt_inv h

/-- A node relocating to the dummy-located `(-s : f32)` is `(-s : f32)` at some locations, with
empty negation and cast hints. -/
theorem reloc_f32NegCastAt_inv {e : Instr Loc} {s : String}
    (h : relocInstr Loc.dummy e =
      f32NegCastAt s Loc.dummy {} Loc.dummy Loc.dummy {} Loc.dummy {}) :
    ∃ li hi lop lo hl lc hc, e = f32NegCastAt s li hi lop lo hl lc hc ∧
      Lower.Hints.isEmpty hl = true ∧ Lower.Hints.isEmpty hc = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLower.reloc_f32NegCastAt_inv h

/-- **Parse, then elaborate and lower, at the source locations.** The node production `expr`
reads from the `f32` window elaborates and lowers to one `f32` constant whose text resolves to
`b`. -/
theorem expr_elab_lower_f32 (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] })
    {ts : Array LToken} {n i : Nat} {r : List Token}
    (h : (KL ts).drop i =
      f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ .semi :: r) :
    ∃ e, frun (Parse.expr ts (n + 8) 0 false) i = .ok ((e, .plain), i +
        (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)).length) ∧
      relocInstr Loc.dummy e = Decompile.Convert.floatLit .f32 b ∧
      ∃ j st', ((elabWith (configWith refs false) e).run env).run st = .ok (j, st') ∧
        st'.store = f32CastStore ∧
        ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
          .ok ([.const (.f32 (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)))],
            lst) ∧
        Resolve.floatBits .f32
          (signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) = .ok b.toNat :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ParseLower.expr_elab_lower_f32
    refs lanes env st info lst b hs h

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32ParseLower
