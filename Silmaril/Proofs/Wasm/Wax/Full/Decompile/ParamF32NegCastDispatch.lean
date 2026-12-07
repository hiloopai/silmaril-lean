module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatAscription.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch

theorem elabAt_negFloat (cfg : Config) (n : Nat) (env : ModuleEnv) (st : State) (s : String)
    (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabAt cfg (n + 2) (negFloatAt s li hi lop lo hl)).run env).run st =
      .ok (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl,
        { st with store := { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] } }) := by
  have hstep := Decompile.Param.FloatSingleton.elabAt_float_step cfg s li hi n env st ht
  rw [hs] at hstep
  rw [elabAt]
  simp only [elabDescWith, negFloatAt, Instr.desc, Instr.info, Instr.hints]
  simp only [ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind] at hstep ⊢
  rw [hstep]
  cases st with
  | mk store locals labels returns reachable uninit holes blockArgs inlineEntry seqUninit replayed unfilled =>
    change store = _ at hs
    subst hs
    simp [one, typeUnOp, getT, Store.get, Store.find, Store.find.go, pure, ReaderT.pure,
      StateT.pure, Except.pure, Except.bind, get, getThe, MonadStateOf.get, StateT.get, annot,
      Instr.info, bind, ReaderT.bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
      MonadLiftT.monadLift]

theorem memory_declines (h : Hooks) (env : ModuleEnv) (st : State) (s : String)
    (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints) :
    ((Memory.lane.run h (f32NegCastAt s li hi lop lo hl lc hc)).run env).run st = .ok (none, st) := by
  simp [Memory.lane, Memory.elab?, Memory.elabCast?, Memory.narrowLoad?, Instr.desc, f32NegCastAt,
    negFloatAt]
  exact ⟨env, rfl⟩

theorem gc_declines (h : Hooks) (env : ModuleEnv) (st : State) (s : String)
    (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints) :
    (((GC.lane false).run h (f32NegCastAt s li hi lop lo hl lc hc)).run env).run st = .ok (none, st) := by
  have hr : ∀ s : State, resolveValType lc .f32 env s = .ok (⟨.f32, none⟩, s) :=
    Decompile.Param.FloatSingleton.resolveValType_f32 env lc
  have hclaim : ∀ G recur, GC.claim? G recur (f32NegCastAt s li hi lop lo hl lc hc) = none := by
    intro G recur
    simp [GC.claim?, f32NegCastAt, GC.constructForm, Instr.desc]
  simp only [GC.lane, GC.laneWith, GC.memoryReceiver?, GC.arrayMethod?, GC.elab?,
    GC.elabBranch?, GC.refTarget, Instr.desc, Instr.info, f32NegCastAt, negFloatAt]
  simp [f32NegCastAt, negFloatAt] at hclaim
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
    (env : ModuleEnv) (st : State) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (lc : Loc)
    (hc : Hints) :
    ((forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (f32NegCastAt s li hi lop lo hl lc hc) then
          return .done (some r, ())
        else
          return .yield (none, ())) env).run st) = .ok ((none, ()), st) := by
  let h := hooksOf (configWith refs false) rec chk
  have hdecline : ∀ l ∈ (configWith refs false).lanes,
      ((l.run h (f32NegCastAt s li hi lop lo hl lc hc)).run env).run st = .ok (none, st) := by
    intro l hl'
    simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Control.lane, Control.elabLane, Instr.desc, f32NegCastAt]
      rfl
    · simp only [Methods.lane, Methods.elabLane, Instr.desc, f32NegCastAt]
      rfl
    · exact memory_declines h env st s li hi lop lo hl lc hc
    · simp [Simd.lane, Simd.elab?, Instr.desc, f32NegCastAt, pure, ReaderT.run, StateT.run]; rfl
    · exact gc_declines h env st s li hi lop lo hl lc hc
    · simp [Handlers.laneWith, Handlers.laneEnv, Handlers.contAscription?, Handlers.elab?,
        Instr.desc, f32NegCastAt, read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
        pure, ReaderT.run, StateT.run]; rfl
    · simp [Calls.laneWith, Calls.envOf, Calls.elab?, Instr.desc, f32NegCastAt, read, readThe,
        MonadReader.read, MonadReaderOf.read, ReaderT.read, pure, ReaderT.run, StateT.run]; rfl
  exact offer_none_of_lanes _ h _ env st hdecline

theorem elabDescWith_f32NegCast (refs : List (String × String × Bool))
    (rec : Instr Loc → ElabM TypedInstr) (chk : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (st st1 : State) (v' : TypedInstr)
    (s : String) (li : Loc) (hi : Hints) (lop lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hrec : ((rec (negFloatAt s li hi lop lo hl)).run env).run st = .ok (v', st1))
    (hcell : v'.info.cells = #[1])
    (hstore : st1.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }) :
    ((elabDescWith (configWith refs false) rec chk (f32NegCastAt s li hi lop lo hl lc hc)).run env).run st =
      .ok (.mk (.cast v' (.ascribed .f32)) ⟨#[2], lc⟩ hc, { st1 with store := f32CastStore }) := by
  unfold elabDescWith
  simp only [f32NegCastAt, Instr.desc, ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  let loop : ElabM (Option TypedInstr × Unit) :=
    forIn (configWith refs false).lanes (none, ()) (fun (l : ElabLane)
      (_acc : Option TypedInstr × Unit) => do
        if let some r ← l.run (hooksOf (configWith refs false) rec chk)
            (.mk (.cast (negFloatAt s li hi lop lo hl) (.ascribed .f32)) lc hc) then
          return .done (some r, ())
        else
          return .yield (none, ()))
  have hlo : loop.run env st = .ok ((none, ()), st) :=
    offer_none refs rec chk env st s li hi lop lo hl lc hc
  change (loop.run env st).bind _ = _
  rw [hlo]
  simp only [Except.bind]
  simp only [ReaderT.bind, StateT.bind, bind]
  have hrec' : rec (negFloatAt s li hi lop lo hl) env st = .ok (v', st1) := hrec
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

theorem elabAt_f32NegCast (refs : List (String × String × Bool)) (fuel : Nat)
    (env : ModuleEnv) (st : State) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc)
    (hl : Hints) (lc : Loc) (hc : Hints) (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabAt (configWith refs false) (fuel + 3) (f32NegCastAt s li hi lop lo hl lc hc)).run env).run
        st =
      .ok (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
          (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) := by
  have hstep := elabAt_negFloat (configWith refs false) fuel env st s li hi lop lo hl ht hs
  have h := elabDescWith_f32NegCast refs (elabAt (configWith refs false) (fuel + 2))
    (elabCheckedAt (configWith refs false) (fuel + 2)) env st _ _ s li hi lop lo hl lc hc hstep rfl
    (by simp)
  simpa [elabAt] using h

theorem elabWith_f32NegCast (refs : List (String × String × Bool))
    (env : ModuleEnv) (st : State) (s : String) (li : Loc) (hi : Hints) (lop lo : Loc)
    (hl : Hints) (lc : Loc) (hc : Hints) (ht : Literal.floatType s = .float)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false) (f32NegCastAt s li hi lop lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩ (.mk (.float s) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
          (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  elabAt_f32NegCast refs (dispatchFuel - 3) env st s li hi lop lo hl lc hc ht hs

theorem elabWith_f32NegCast_bits (refs : List (String × String × Bool))
    (env : ModuleEnv) (st : State) (b : BitVec 32) (li : Loc) (hi : Hints) (lop lo : Loc)
    (hl : Hints) (lc : Loc) (hc : Hints)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] }) :
    ((elabWith (configWith refs false)
        (f32NegCastAt (Decompile.Param.floatMag 8 23 b.toNat) li hi lop lo hl lc hc)).run env).run st =
      .ok (.mk (.cast (.mk (.unOp ⟨.neg, lop⟩
          (.mk (.float (Decompile.Param.floatMag 8 23 b.toNat)) ⟨#[1], li⟩ hi)) ⟨#[1], lo⟩ hl)
          (.ascribed .f32)) ⟨#[2], lc⟩ hc,
        { st with store := f32CastStore }) :=
  elabWith_f32NegCast refs env st _ li hi lop lo hl lc hc
    (Decompile.Param.F32ClassifierFinite.floatType_f32 b) hs

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32NegCastDispatch
