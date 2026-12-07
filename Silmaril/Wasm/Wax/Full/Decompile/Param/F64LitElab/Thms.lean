module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF64LitElab

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64LitElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem elabAt_float_step (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (n : Nat) (env : ModuleEnv) (st : State) :
    ((elabAt cfg (n + 1) (.mk (.float s) loc hints)).run env).run st =
      .ok (.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root (Literal.floatType s)) } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64LitElab.elabAt_float_step
    cfg s loc hints n env st

theorem checkValues_float_to_f64 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (w : InferredType)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f64, none⟩), .root w] })
    (hw : w = .float ∨ w = .valtype ⟨.f64, none⟩) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.f64, none⟩), .root (.valtype ⟨.f64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64LitElab.checkValues_float_to_f64
    cfg env loc s w hs hw

theorem floatMag_f64_classifier (b : BitVec 64) :
    Literal.floatType (floatMag 11 52 b.toNat) = .float ∨
      Literal.floatType (floatMag 11 52 b.toNat) = .valtype f64 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64LitElab.floatMag_f64_classifier b

theorem checkValues_floatMag_f64 (cfg : Config) (env : ModuleEnv) (loc : Loc)
    (s : State) (b : BitVec 64)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f64, none⟩),
      .root (Literal.floatType (floatMag 11 52 b.toNat))] }) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.f64, none⟩), .root (.valtype ⟨.f64, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64LitElab.checkValues_floatMag_f64
    cfg env loc s b hs

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64LitElab
