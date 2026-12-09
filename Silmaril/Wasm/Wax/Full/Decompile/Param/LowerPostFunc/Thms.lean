module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerGlobals.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerPostFunc

/-! # The post-pass on an emitted function, and the driver's output on the constant template

* `reorderGuardedNeeded_of_noImportIf`, `reorderGuarded_of_noImportIf`: on fields that are
  neither imports nor conditionals, `reorderGuarded` changes nothing (production definitions,
  any field list).
* `synthesizedFields_noImportIf`: every synthesized field (a type or a declarative element
  segment) is such a field.
* `lowerFuncWith_func`: every field `lowerFuncWith` returns is a `.func` field.
* `postPassOf_func`: for a `.func` field and **any** provenance piece `P` of the function (so
  independently of the value of the `partial` `stmtNodes`), the post-pass is the `rec`-sentinel
  check followed by the output `out ++ synthesizedFields remap [] out`, provenance
  `[.leaf 0, P]` plus one `.leaf 0` per synthesized field, complete provenance, no forms.
* `lowerModuleAll_constAst_out`: so `lowerModuleAll (constAst b) {}` is the production
  elaboration call, `lowerFuncWith`, the sentinel check on `[t_0's type field, the function
  field]`, then that output, with complete provenance.

For every `b`, checked by the kernel; no evaluation premise. `Elab.run`/`elabFuncWith`,
`lowerFuncWith`'s code, `synthesizedFields` on the symbolic function field and `stmtNodes` are
not evaluated.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem reorderGuardedNeeded_of_noImportIf (fs : List Target.Text.ModuleField) (h : ∀ f ∈ fs, NoImportIf f) :
    Lower.reorderGuardedNeeded fs = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.reorderNeeded_false fs h

theorem reorderGuarded_of_noImportIf (fs : List Target.Text.ModuleField) (h : ∀ f ∈ fs, NoImportIf f) :
    Lower.reorderGuarded fs = fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.reorder_id fs h

theorem synthesizedFields_noImportIf (remap : String → String) (sigs : List (String × Silmaril.Wasm.Wax.Full.FuncType))
    (fs : List Target.Text.ModuleField) (d : Bool) :
    ∀ f ∈ Lower.synthesizedFields remap sigs fs d, NoImportIf f :=
  Proofs.Wasm.Wax.Full.Decompile.Param.synth_noImportIf remap sigs fs d

theorem lowerFuncWith_func {lanes t name typ sign body attrs label f}
    (h : Lower.lowerFuncWith lanes t name typ sign body attrs label = .ok f) :
    ∃ id tu ls code es pr, f = Target.Text.ModuleField.func id tu ls code es pr :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerFuncWith_func h

theorem postPassOf_func (remap : String → String) (P : Pipeline.Provenance.Piece) (id : Option String)
    (tu : Target.TTypeUse) (ls : List (Option String × Target.TValType))
    (code : List Target.TInstr) (es : List String) (pr : Option Target.Priority) :
    let field : Target.Text.ModuleField := .func id tu ls code es pr
    let out := [constTypesField remap, field]
    postPassOf remap (Lower.FieldState.mk constEnv out none [] [.leaf 0, P]
        (!([field].any isModuleIf)) [] []) = (do
      recSentinel out
      let synth := Lower.synthesizedFields remap [] out
      pure ({ name := none, fields := out ++ synth }, [.leaf 0, P] ++ synth.map fun _ => .leaf 0,
        true, [], [])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.post_func remap P id tu ls code es pr

theorem lowerModuleAll_constAst_out (b : BitVec 32) : Lower.lowerModuleAll (constAst b) {} = (do
    let (typed, store) ← Lower.liftDiag (Elab.run constEnv
      (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [Decompile.Convert.intLit .i32 b] Loc.dummy none))
    let field ← Lower.lowerFuncWith (constFieldCtx b).lanes
      ⟨store, { remap := (constFieldCtx b).info.remap, structFields := (constFieldCtx b).info.structFields }⟩
      (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩) typed [exportRun] none
    let out := [constTypesField (constFieldCtx b).info.remap, field]
    recSentinel out
    let synth := Lower.synthesizedFields (constFieldCtx b).info.remap [] out
    pure ({ name := none, fields := out ++ synth },
      [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])] ++ synth.map fun _ => .leaf 0,
      true, [], [])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst_out b

end Silmaril.Wasm.Wax.Full.Decompile.Param
