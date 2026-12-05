module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Typing.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarEntry

@[expose] public section

/-! # Function entry for the scalar subprofile: theorems

For scalar parameters `ps`, the three local environments that the scalar theorems assume hold
at function entry, for the environment `paramsΓ ps`.

* **Full elaborator.**
  - `elabFuncWith_eq` splits `Elab.elabFuncWith` into parameter binding (`bindParamsM`) and the
    rest (`funcBody`), definitionally.
  - `elabFuncWith_entry` and `elab_run_entry`: elaborating a function with scalar parameters is
    elaborating it with none from `paramState ps`, up to the scope `withScope` restores.
  - `envOk_entry`: `paramState ps` satisfies `EnvOk (paramsΓ ps)`.
* **Fragment.** `varsAgree_entry`: the fragment's parameter variables (`fragParamVars`)
  satisfy `VarsAgree (paramsΓ ps)`.
* **Lowering and resolution.** `lowerFuncWith_eq` shows that `Lower.lowerFuncWith` lowers the
  body from `lowerEntry`. `localsAgree_entry`: if the parameter names are distinct and not
  reserved, `lowerEntry` and the resolver's local space satisfy `LocalsAgree (paramsΓ ps)`.
  The local space is the parameter ids (`funcType_paramIds`) followed by the allocated locals.

**Counterexample: repeated parameter names.** The hypotheses on names are needed.
`fn f(x: i32, x: i32) -> i32 { x }` is accepted by the fragment compiler (`x` is the second
parameter). The full pipeline instead fails to resolve, with `unknown local $x_2`.
`lowerFuncWith` renames the repeated parameter with `Namespace.add`, but the type use it emits
keeps the source names (`Lower.funcType`). Reserved names would be renamed the same way. The
full parser rejected the reserved words tried as parameter names (`on`, `nan`, `open`).
`LocalsAgree` is proved for distinct, unreserved names.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- `elabFuncWith` binds the parameters, then runs `funcBody`. -/
theorem elabFuncWith_eq (cfg : Config) (params : List (Option Ident × Wax.Full.ValType))
    (results : List Wax.Full.ValType) (body : List (Instr Loc)) (loc : Loc) (label : Option Label) :
    elabFuncWith cfg params results body loc label =
      withScope (bindParamsM params >>= fun _ => funcBody cfg results body loc label) :=
  Proofs.Entry.elabFuncWith_eq cfg params results body loc label

/-- Elaborating a function with scalar parameters, from any state `σ`, is elaborating it with no
parameters after `bindParam` has bound them. -/
theorem elabFuncWith_entry (cfg : Config) (ps : List (Option Ident × Scalar))
    (results : List Wax.Full.ValType) (body : List (Instr Loc)) (loc : Loc) (label : Option Label)
    (menv : ModuleEnv) (σ : State) :
    elabFuncWith cfg (toParams ps) results body loc label menv σ =
      (elabFuncWith cfg [] results body loc label menv (ps.foldl bindParam σ)).map
        (fun p => (p.1, { p.2 with locals := σ.locals })) :=
  Proofs.Entry.entry_eq cfg ps results body loc label menv σ

/-- `Elab.run` (as module lowering calls it) on a function with scalar parameters: the body is
elaborated from `paramState ps`. -/
theorem elab_run_entry (cfg : Config) (ps : List (Option Ident × Scalar))
    (results : List Wax.Full.ValType) (body : List (Instr Loc)) (loc : Loc) (label : Option Label)
    (menv : ModuleEnv) :
    Elab.run menv (elabFuncWith cfg (toParams ps) results body loc label) =
      (elabFuncWith cfg [] results body loc label menv (paramState ps)).map
        (fun p => (p.1, p.2.store)) :=
  Proofs.Entry.run_entry cfg ps results body loc label menv

/-- **`EnvOk` at function entry.** -/
theorem envOk_entry (ps : List (Option Ident × Scalar)) : EnvOk (paramsΓ ps) (paramState ps) :=
  (Proofs.Entry.envOk_params ps).1

/-- **`VarsAgree` at function entry**: the fragment's context for a function whose parameters
have names `ps.map (·.1)` and Core types `ps.map (·.2.core)`. -/
theorem varsAgree_entry (ps : List (Option Ident × Scalar)) (ctx : Wax.Elab.FCtx)
    (h : ctx.vars = fragParamVars (ps.map (·.1.map (·.desc))) (ps.map (·.2.core))) :
    VarsAgree (paramsΓ ps) ctx :=
  Proofs.Entry.varsAgree_params ps ctx h

/-- `lowerFuncWith` lowers the body from `lowerEntry`. -/
theorem lowerFuncWith_eq (lanes : List Lower.LowerLane) (t : Typing) (name : Ident)
    (typ : Option Ident) (sign : Option Wax.Full.FuncType) (body : List TypedInstr)
    (attrs : List Attribute) (label : Option Label) :
    Lower.lowerFuncWith lanes t name typ sign body attrs label = (do
      let (code, st) ← ((body.mapM (Lower.lowerWith lanes)).run t).run
        (lowerEntry label ((sign.map (·.params)).getD []))
      let tu : Target.TTypeUse :=
        (typ.map (Lower.index t.info.remap), sign.map (Lower.funcType t.info.remap))
      return .func (some name.desc) tu st.allocated.reverse code.flatten
        (← Lower.exports name.desc attrs) (Lower.compilationPriority attrs)) := rfl

/-- The parameter ids of the type use `lowerFuncWith` emits: the source names. -/
theorem funcType_paramIds (remap : String → String) (sign : Wax.Full.FuncType) :
    (Lower.funcType remap sign).params.toList.map (·.1) =
      sign.params.map fun p => p.desc.1.map (·.desc) := by
  simp [Lower.funcType]

/-- **`LocalsAgree` at function entry**, for distinct parameter names that are not reserved.
`sps` are the lowered signature's parameters, `extra` the names of the allocated locals that
follow them in the resolver's local space. -/
theorem localsAgree_entry (ps : List (Option Ident × Scalar))
    (sps : List (Located (Option Ident × Wax.Full.ValType)))
    (hs : sps.map (·.desc.1) = ps.map (·.1)) (hnd : (paramNames ps).Nodup)
    (hres : ∀ x ∈ paramNames ps, x ∉ Lower.reservedWords) (label : Option Label)
    (renv : Resolve.Env) (extra : List (Option String))
    (hloc : renv.locals = ((sps.map fun p => p.desc.1.map (·.desc)) ++ extra).toArray)
    (hex : ∀ x ∈ paramNames ps, some x ∉ extra) :
    LocalsAgree (paramsΓ ps) (lowerEntry label sps) renv :=
  Proofs.Entry.localsAgree_entry ps sps hs hnd hres label renv extra hloc hex

end Silmaril.Wasm.Wax.Full.Fragment
