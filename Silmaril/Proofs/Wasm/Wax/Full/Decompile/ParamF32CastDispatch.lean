module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatAscription.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

theorem memory_declines (h : Hooks) (env : ModuleEnv) (st : State) (s : String)
    (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints) :
    ((Memory.lane.run h (f32CastAt s lo hl lc hc)).run env).run st = .ok (none, st) := by
  simp [Memory.lane, Memory.elab?, Memory.elabCast?, Memory.narrowLoad?, Instr.desc, f32CastAt]
  exact ⟨env, rfl⟩

theorem gc_declines (h : Hooks) (env : ModuleEnv) (st : State) (s : String)
    (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints) :
    (((GC.lane false).run h (f32CastAt s lo hl lc hc)).run env).run st = .ok (none, st) := by
  have hr : ∀ s : State, resolveValType lc .f32 env s = .ok (⟨.f32, none⟩, s) :=
    Decompile.Param.FloatSingleton.resolveValType_f32 env lc
  have hclaim : ∀ G recur, GC.claim? G recur (f32CastAt s lo hl lc hc) = none := by
    intro G recur
    simp [GC.claim?, f32CastAt, GC.constructForm, Instr.desc]
  simp only [GC.lane, GC.laneWith, GC.memoryReceiver?, GC.arrayMethod?, GC.elab?,
    GC.elabBranch?, GC.refTarget, Instr.desc, Instr.info, f32CastAt]
  simp [f32CastAt] at hclaim
  simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, read, readThe, MonadReader.read,
    MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hr,
    hclaim]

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

theorem offer_none (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr) (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st : State) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints) :
    ((forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (f32CastAt s lo hl lc hc) then
          return .done (some r, ())
        else
          return .yield (none, ())) env).run st) = .ok ((none, ()), st) := by
  let h := hooksOf (configWith refs false) rec chk
  have hdecline : ∀ l ∈ (configWith refs false).lanes,
      ((l.run h (f32CastAt s lo hl lc hc)).run env).run st = .ok (none, st) := by
    intro l hl'
    simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Control.lane, Control.elabLane, Instr.desc, f32CastAt]
      rfl
    · simp only [Methods.lane, Methods.elabLane, Instr.desc, f32CastAt]
      rfl
    · exact memory_declines h env st s lo hl lc hc
    · simp [Simd.lane, Simd.elab?, Instr.desc, f32CastAt, pure, ReaderT.run, StateT.run]; rfl
    · exact gc_declines h env st s lo hl lc hc
    · simp [Handlers.laneWith, Handlers.laneEnv, Handlers.contAscription?, Handlers.elab?,
        Instr.desc, f32CastAt, read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
        pure, ReaderT.run, StateT.run]; rfl
    · simp [Calls.laneWith, Calls.envOf, Calls.elab?, Instr.desc, f32CastAt, read, readThe,
        MonadReader.read, MonadReaderOf.read, ReaderT.read, pure, ReaderT.run, StateT.run]; rfl
  exact offer_none_of_lanes _ h _ env st hdecline

theorem elabDescWith_f32Cast (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr) (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st st1 : State) (v' : TypedInstr)
    (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hrec : ((rec (.mk (.float s) lo hl)).run env).run st = .ok (v', st1))
    (hcell : v'.info.cells = #[1])
    (hstore : st1.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }) :
    ((elabDescWith (configWith refs false) rec chk (f32CastAt s lo hl lc hc)).run env).run st =
      .ok (.mk (.cast v' (.ascribed .f32)) ⟨#[2], lc⟩ hc, { st1 with store := f32CastStore }) := by
  unfold elabDescWith
  simp only [f32CastAt, Instr.desc, ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  let loop : ElabM (Option TypedInstr × Unit) :=
    forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (.mk (.cast (.mk (.float s) lo hl) (.ascribed .f32)) lc hc) then
          return .done (some r, ())
        else
          return .yield (none, ()))
  have hlo : loop.run env st = .ok ((none, ()), st) :=
    offer_none refs rec chk env st s lo hl lc hc
  change (loop.run env st).bind _ = _
  rw [hlo]
  simp only [Except.bind]
  simp only [ReaderT.bind, StateT.bind, bind]
  have hrec' : rec (.mk (.float s) lo hl) env st = .ok (v', st1) := hrec
  rw [hrec']
  simp only [Except.bind]
  have hone : one v' env st1 = .ok (1, st1) := by
    unfold one
    simp [hcell, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [hone]
  simp only
  have hconv := Decompile.Param.FloatAscription.typeConversion_f32_root env st1 .float lc
    hstore rfl
  simp only [ReaderT.run, StateT.run] at hconv
  simp only [Instr.info, Instr.hints]
  rw [hconv]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, annot, hstore, f32CastStore]

theorem elabAt_f32Cast (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (st : State) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 2) (f32CastAt s lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) := by
  have hstep := Decompile.Param.FloatSingleton.elabAt_float_step (configWith refs false) s lo hl
    fuel env st ht
  rw [hs] at hstep
  have h := elabDescWith_f32Cast refs (elabAt (configWith refs false) (fuel + 1))
    (elabCheckedAt (configWith refs false) (fuel + 1)) env st _ _ s lo hl lc hc hstep rfl
    (by simp)
  simpa [elabAt] using h

theorem elabWith_f32Cast (refs : List (String × String × Bool))
    (env : ModuleEnv) (st : State) (s : String) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false) (f32CastAt s lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.float s) ⟨#[1], lo⟩ hl) (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  elabAt_f32Cast refs (dispatchFuel - 2) env st s lo hl lc hc ht hs

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32CastDispatch
