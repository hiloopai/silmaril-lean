module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Defs

@[expose] public section

/-! # The driver's function step after elaboration

`funcStepLower` is the tail of `Lower.FuncOwner.funcStep` once the body has been elaborated to
`typed` with store `store`: lower the typed function (`lowerFuncWith`), add the start and
guarded-export fields, and assemble the provenance and form batches. It is copied verbatim from
`funcStep`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

/-- `funcStep` after its elaboration: lower the typed body and assemble the state. -/
def funcStepLower (n : Ident) (typ : Option Ident)
    (sign : Option FuncType) (label : Option Label) (body : List (Instr Loc))
    (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (ownerRun : Loc → Bool → Option Nat) (typed : List TypedInstr) (store : Store) :
    Except String FieldState := do
  let field ← lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩
    n typ sign typed attrs label
  let guarded ← guardedExportFields .func n.desc attrs
  let emitted := [field] ++ startFields n.desc attrs ++ guarded
  pure { st with
    out := st.out ++ emitted
    prov := st.prov ++ (.func C.run (stmtNodes ownerRun (body.flatMap Conditions.instrItems)) ::
      List.replicate (emitted.length - 1) (.leaf C.run))
    provComplete := st.provComplete && !(emitted.any (· matches .moduleIf ..))
    formBatches :=
      if C.opts.collectForms then fieldForms ⟨store, C.info⟩ typed :: st.formBatches
      else st.formBatches
    aliasBatches := if C.opts.collectForms && !C.opts.conditionalAliases.isEmpty then
        aliasForms ⟨store, C.info⟩ C.opts.conditionalAliases typed :: st.aliasBatches
      else st.aliasBatches }

end Silmaril.Wasm.Wax.Full.Decompile.Param
