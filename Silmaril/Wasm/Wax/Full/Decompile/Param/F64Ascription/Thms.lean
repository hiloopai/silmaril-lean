module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF64Ascription

/-! # Preservation of a WAX float literal ascribed f64

These laws start at a located expression with empty hints. The elaborator supplies the
annotations. The lowering result is one constant, even for a negative spelling.
No statement about parsing a module or choosing where to insert ascriptions is needed here.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription

open Elab

/-- The classifier may leave the fresh literal cell flexible or already fix its width.
In either case the prefix of the store survives and both new roots hold f64. -/
theorem conversion (env : ModuleEnv) (st : State) (mag : String) (loc : Loc) :
    typeConversion loc st.store.nodes.size (.ascribed .f64) env
        { st with store := (st.store.make (Literal.floatType mag)).2 } =
      .ok (st.store.nodes.size + 1, { st with store := pushN st.store (.valtype f64) 2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64Ascription.conversion env st mag loc

/-- Exact located output of the production registry, including the shared cell for the sign. -/
theorem elaborate (refs : List (String × String × Bool)) (env : ModuleEnv) (st : State)
    (neg : Bool) (mag : String) (lo lop li lc : Loc) :
    elabWith (configWith refs false) (source neg mag lo lop li lc) env st =
      .ok (typed neg mag lo lop li lc st.store.nodes.size,
        { st with store := pushN st.store (.valtype f64) 2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64Ascription.elaborate refs env st neg mag lo lop li lc

/-- With the store produced by elaboration, the ascription emits no additional opcode. -/
theorem lower (lanes : List Lower.LowerLane) (s : Store) (info : TypeInfo) (lst : Lower.LState)
    (neg : Bool) (mag : String) (lo lop li lc : Loc) :
    Lower.lowerWith lanes (typed neg mag lo lop li lc s.nodes.size)
        { store := pushN s (.valtype f64) 2, info } lst =
      .ok ([.const (.f64 (signedText neg mag))], lst) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64Ascription.lower lanes s info lst neg mag lo lop li lc

/-- On the decompiler's sign and magnitude the resolver recovers every bit, including NaNs. -/
theorem preserve (b : BitVec 64) (lo lop li lc : Loc) (refs : List (String × String × Bool))
    (env : ModuleEnv) (st : State) (lanes : List Lower.LowerLane) (info : TypeInfo) (lst : Lower.LState) :
    let neg := floatNeg 11 52 b.toNat
    let mag := floatMag 11 52 b.toNat
    ∃ j st', elabWith (configWith refs false) (source neg mag lo lop li lc) env st = .ok (j, st') ∧
      Lower.lowerWith lanes j { store := st'.store, info } lst =
        .ok ([.const (.f64 (signedText neg mag))], lst) ∧
      Resolve.floatBits .f64 (signedText neg mag) = .ok b.toNat :=
  ⟨_, _, elaborate refs env st _ _ lo lop li lc, lower lanes st.store info lst _ _ lo lop li lc,
    floatBits_decompiled .f64 b⟩

/-- On the returned cell a cast to f32 leaves the store unchanged.
The corresponding numeric lowering table selects a demotion. -/
theorem demote (env : ModuleEnv) (st : State) (loc : Loc) :
    let st' := { st with store := pushN st.store (.valtype f64) 2 }
    castNumeric loc (st.store.nodes.size + 1) .f32 env st' = .ok (true, st') ∧
      Lower.castInstr (.valtype .f32) .f64 .f32 = .ok (some .f32DemoteF64) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F64Ascription.demote env st loc

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription
