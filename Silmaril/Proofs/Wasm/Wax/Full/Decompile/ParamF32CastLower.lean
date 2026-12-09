module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32CastLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

theorem lowerAt_f32Cast (lanes : List Lower.LowerLane) (n : Nat) (T : Typing)
    (st : Lower.LState) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], lo⟩ hl) = some .f32) :
    ((Lower.lowerAt lanes (n + 2)
      (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 s)], st) :=
  Decompile.Param.lowerAt_ascribed lanes (n + 1) T st _ .f32 _ hc hhc _ _
    (Decompile.Param.FloatCompile.lowerAt_float_f32 lanes n T st s _ hl hhl hT)

theorem lowerWith_f32Cast (lanes : List Lower.LowerLane) (T : Typing)
    (st : Lower.LState) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (.mk (.float s) ⟨#[1], lo⟩ hl) = some .f32) :
    ((Lower.lowerWith lanes
      (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc)).run T).run st =
      .ok ([.const (.f32 s)], st) := by
  unfold Lower.lowerWith
  rw [show Lower.dispatchFuel = (Lower.dispatchFuel - 2) + 2 by
    simp [Lower.dispatchFuel]]
  exact lowerAt_f32Cast lanes _ T st s lo hl lc hc hhl hhc hT

theorem valType_f32CastStore (info : TypeInfo) (s : String) (lo : Loc) (hl : Hints) :
    ({ store := f32CastStore, info := info } : Typing).valType?
      (.mk (.float s) ⟨#[1], lo⟩ hl) = some .f32 := by
  simp [Typing.valType?, Typing.types, Store.get, Store.find, Store.find.go, f32CastStore,
    InferredType.default?, Typing.unpack, Instr.info]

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
  ⟨_, _, elabWith_f32Cast refs env st s lo hl lc hc ht hs,
    lowerWith_f32Cast lanes _ lst s lo hl lc hc hhl hhc (valType_f32CastStore info s lo hl)⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32CastLower
