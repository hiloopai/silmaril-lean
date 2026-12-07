module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatSingleton

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Lower

theorem seq_single_float_f32 (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (ht : Literal.floatType s = .float)
    (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg) [.mk (.float s) loc hints]
      (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints],
        #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } ∧
      st'.reachable = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.seq_single_float_f32
    cfg s loc hints env st ht hholes _hargs

theorem seq_single_float_f32_mag (cfg : Config) (b : BitVec 32) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State)
    (ht : Literal.floatType (floatMag 8 23 b.toNat) = .float)
    (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg)
      [.mk (.float (floatMag 8 23 b.toNat)) loc hints]
      (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.float (floatMag 8 23 b.toNat))
          ⟨#[st.store.nodes.size], loc⟩ hints], #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } ∧
      st'.reachable = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.seq_single_float_f32_mag
    cfg b loc hints env st ht hholes _hargs

theorem seq_single_float_f32_zero (cfg : Config) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (hholes : st.holes = []) (_hargs : st.blockArgs = #[]) :
    ∃ st', ((seqWith (elabWith cfg) [.mk (.float "0x0p+0") loc hints]
      (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run st =
      .ok (([.mk (.float "0x0p+0") ⟨#[st.store.nodes.size], loc⟩ hints],
        #[st.store.nodes.size], true), st') ∧
      st'.store = { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } ∧
      st'.reachable = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.seq_single_float_f32_zero
    cfg loc hints env st hholes _hargs

theorem floatType_inf : Literal.floatType "inf" = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.floatType_inf

theorem floatType_nan : Literal.floatType "nan" = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.floatType_nan

theorem checkValues_float_to_f32 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f32, none⟩), .root .float] }) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.f32, none⟩), .root (.valtype ⟨.f32, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.checkValues_float_to_f32 cfg env loc s hs

theorem resolveValType_f32 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .f32 env s = .ok (⟨.f32, none⟩, s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.resolveValType_f32 env loc s

theorem elabFuncWith_f32_setup (cfg : Config) (env : ModuleEnv) (body : List (Instr Loc))
    (lf : Loc) :
    Elab.run env (elabFuncWith cfg [] [.f32] body lf none) =
      (((elabFuncWithBody cfg [.f32] body lf none #[0]).run env).run floatElabSetupState).map
        fun (a, s) => (a, s.store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.elabFuncWith_f32_setup cfg env body lf

theorem elabFuncWithBody_f32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run
      floatElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = floatNumberStore)
    (hl : s2.labels = floatElabSeqState.labels) :
    ((elabFuncWithBody cfg [.f32] [i] lf none #[0]).run env).run floatElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [], store := floatF32Store }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.elabFuncWithBody_f32_single
    cfg env lf i j s2 hseq hj hs hl

theorem elabFuncWith_f32_single (cfg : Config) (env : ModuleEnv) (lf : Loc) (i : Instr Loc)
    (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.f32, none⟩, elabCheckedWith cfg))).run env).run
      floatElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = floatNumberStore)
    (hl : s2.labels = floatElabSeqState.labels) :
    Elab.run env (elabFuncWith cfg [] [.f32] [i] lf none) = .ok ([j], floatF32Store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.elabFuncWith_f32_single
    cfg env lf i j s2 hseq hj hs hl

theorem elabAt_float_step (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (n : Nat) (env : ModuleEnv) (st : State) (ht : Literal.floatType s = .float) :
    ((elabAt cfg (n + 1) (.mk (.float s) loc hints)).run env).run st =
      .ok (.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root InferredType.float) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSingleton.elabAt_float_step cfg s loc hints n env st ht

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton
