module

public import Silmaril.Logic.Lem.Shallow.Checkpoint.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
public meta import Lean.Elab.Command

/-! # Reusable kernel checkpoints for a closed Lem link -/

namespace Silmaril.Logic.Lem.Shallow
open Lean Elab Command Checkpoint

/-- Weak head reduction only *proposes* a payload. Preserve sharing in the
typed code, and submit a safe definition and a separate equation to the
kernel. The equation checks the request with its original hooks and world. -/
private meta def saveBatch (out src : Ident) : CommandElabM Bool := do
  let id := (← getCurrNamespace) ++ out.getId.str "value"
  let term ← `(offer (Cursor.steps $src))
  let found ← liftTermElabM do
    let r ← Term.elabTermAndSynthesize term none
    let .ok x := Kernel.whnf (← getEnv) {} r | throwError "cannot reduce this Lem batch"
    if x.isAppOfArity ``Option.none 1 then return false
    unless x.isAppOfArity ``Option.some 2 do throwError "stuck reducing Lem compiler result"
    let ty := (← Meta.inferType r).appArg!
    let a := ShareCommon.shareCommon' x.appArg!
    addDecl (.defnDecl {
      name := id, levelParams := [], type := ty, value := a,
      hints := .regular 1, safety := .safe})
    return true
  if found then
    let v := mkIdent id
    elabCommand (← `(noncomputable def $out := Cursor.commit $src $v (by lem_rfl)))
  return found

public section

/-- Retain the file names, positions, declarations of types and witnesses,
and module scopes for a *proposal* to the Standard allocator. -/
@[expose] def Checkpoint.allocationInputs (fs : List Surface.File) : List Surface.File :=
  fs.map fun f => { f with decls := f.decls.filter (fun d =>
    d.val matches .types .. | .relations .. | .modules .. | .moduleAlias .. | .moduleDef ..) }

/-- Reduce the proposal once, outside the compiler. No correctness claim
is made for the filter. In particular it need not preserve arbitrary policies. -/
scoped elab "lem_allocation% " fs:term:max : term => do
  let e ← Term.elabTermAndSynthesize (← `(Checkpoint.allocationInputs $fs)) none
  return ShareCommon.shareCommon' (← Meta.withTransparency .all (Meta.reduce e))

/-- Certify a compact plan on the full input. A different root
must prove its own preparation equation before reusing this plan. -/
scoped macro "lem_plan " name:ident " for " target:term:max " from " fs:term:max " with " profile:term:max : command => do
  let checked := mkIdent (name.getId.str "checked")
  `(noncomputable def $name := (success
      (Standard.prepare $target (lem_allocation% $fs) (profile := $profile)) (by lem_rfl)).val
    theorem $checked : Standard.prepare $target $fs (profile := $profile) = .ok $name := by lem_rfl)

/-- Check one compiler batch and retain a named continuation. -/
scoped elab "lem_checkpoint " out:ident " from " src:ident : command => do
  unless ← saveBatch out src do throwError "no successful pending Lem compiler batch"

/-- Cache each remaining compiler call. Finish with the ordinary link
equation. A failed check cannot construct the resulting subtype. -/
scoped elab "lem_cache " out:ident " from " src:ident : command => do
  let mut cursor := src
  let mut i := 0
  repeat
    let stage := mkIdent (out.getId.str s!"batch{i}")
    unless ← saveBatch stage cursor do break
    cursor := stage
    i := i + 1
  elabCommand (← `(noncomputable def $out := Cursor.finish $cursor (by lem_rfl)))

end
end Silmaril.Logic.Lem.Shallow
