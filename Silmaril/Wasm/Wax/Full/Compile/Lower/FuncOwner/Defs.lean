module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # The second-pass `.func` step with a single elaboration

`funcStep` restates the `.func` case of production `Lower.lowerField` (second pass,
`globalsOnly = false`) when the body is elaborated once. That is always the case without owner
scopes, and with owner scopes when the body has no statement-level conditional. `Elab.run` is
left symbolic. The two inputs that depend on owner mode are parameters:
`globals`, the globals the body is elaborated in, and `ownerRun`, which reaches only the
provenance piece (`stmtNodes`). -/

namespace Silmaril.Wasm.Wax.Full.Lower.FuncOwner

open Silmaril.Wasm.Wax.Full

/-- The second-pass `.func` step with one elaboration of the body. `globals` and
`ownerRun` are the only inputs that depend on owner mode. -/
def funcStep (f : Located (ModuleField Loc)) (n : Ident) (typ : Option Ident)
    (sign : Option FuncType) (label : Option Label) (body : List (Instr Loc))
    (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (globals : List (String × Bool × ValType)) (ownerRun : Loc → Bool → Option Nat) :
    Except String FieldState := do
  let s ← funcSigOf st.env.types typ sign
  let (typed, store) ← liftDiag (Elab.run { st.env with globals }
    (Elab.elabFuncWith C.cfg (s.params.map (·.desc)) s.results body f.loc label))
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

end Silmaril.Wasm.Wax.Full.Lower.FuncOwner
