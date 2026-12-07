module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferFold.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64MemoryDecline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GcDeclineI64.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

private theorem offer_none_of_lanes
    (L : List ElabLane) (h : Hooks) (i : Instr Loc) (env : ModuleEnv) (st : State)
    (hf : ∀ l ∈ L, ((l.run h i).run env).run st = .ok (none, st)) :
    ((forIn L (none, ()) (fun (l : ElabLane) (_acc : Option TypedInstr × Unit) => do
      if let some r ← l.run h i then return .done (some r, ())
      else return .yield (none, ())) env).run st) = .ok ((none, ()), st) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind, StateT.run]
    have hl : l.run h i env st = .ok (none, st) := hf l (by simp)
    rw [hl]
    simp only
    apply ih
    intro l' hl'
    exact hf l' (by simp [hl'])

theorem i64CastOfferNone
    (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc) (hints : Hints) :
    ((forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (i64LitAt b lo lop li lc) then
          return .done (some r, ())
        else
          return .yield (none, ())) env).run st) = .ok ((none, ()), st) := by
  let h := hooksOf (configWith refs false) rec chk
  have hdecline : ∀ l ∈ (configWith refs false).lanes,
      ((l.run h (i64LitAt b lo lop li lc)).run env).run st = .ok (none, st) := by
    intro l hl
    simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Control.lane, Control.elabLane, Instr.desc]
      rfl
    · simp only [Methods.lane, Methods.elabLane, Instr.desc]
      rfl
    · exact
        Silmaril.Wasm.Wax.Full.Decompile.Param.memory_lane_declines_i64_literal_cast
          h env st b lo lop li lc hints
    · simp [Simd.lane, Simd.elab?, Instr.desc, pure, ReaderT.run, StateT.run]; rfl
    · exact gcLane_decline_i64Lit_uncond h env st b lo lop li lc
    · simp [Handlers.laneWith, Handlers.laneEnv, Handlers.contAscription?, Handlers.elab?,
        Instr.desc, read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
        pure, ReaderT.run, StateT.run]; rfl
    · simp [Calls.laneWith, Calls.envOf, Calls.elab?, Instr.desc, read, readThe,
        MonadReader.read, MonadReaderOf.read, ReaderT.read, pure, ReaderT.run, StateT.run]; rfl
  exact offer_none_of_lanes _ h _ env st hdecline

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
