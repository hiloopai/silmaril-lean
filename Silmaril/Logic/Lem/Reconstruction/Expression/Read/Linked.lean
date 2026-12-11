module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
public import Silmaril.Logic.Lem.Shallow.Targets

/-! # Reading the saved body at an original public definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read
open Core Elaboration

variable {target : Surface.Target} {reg : Registry} {start : World} {files : List Surface.File}
  (b : Build target reg start files) (path : Key) (sig : Elaboration.Signature)
  {X : Namespace → Forms sig.params}
  (code : ∀ ns, Handler (X ns) (Site.Code b.world.frag)) (ok : ∀ ns, Condition (X ns) b.world.frag)

/-- Both the located job and the saved expansion are tied to the public
symbol. An unsigned job uses the requested scheme and parameter names. -/
structure Definition where
  value : Shallow.Value b path sig.scheme
  ns : Namespace
  spec : Option Elaboration.Signature
  rhs : Surface.Expr
  job : Job.definition value.key ns spec rhs ∈ b.files.jobs
  signature : spec = none ∨ spec = some sig
  available : (b.world.bodyAt value.key).isSome
  result : Result b.world ns (code ns) (ok ns) [] Fin.elim0 rhs.val (value.saved available)

/-- Resolve the export once. Only original jobs at its canonical key
are candidates. Use the definition's visibility even in a later file. -/
def definitionWith? (root : Key → ∀ ns, Reader b.world ns (code ns) (ok ns)) :
    Option (Definition b path sig code ok) := do
  let some v := Shallow.value? b path sig.scheme | none
  if h : (b.world.bodyAt v.key).isSome then
    let body := v.saved h
    b.files.jobs.attach.findSome? fun
      | ⟨.definition k ns spec rhs, job⟩ => do
        if e : k = v.key then
          if s : spec = none ∨ spec = some sig then
            let u ← root k ns [] Fin.elim0 rhs.val body
            return ⟨v, ns, spec, rhs, e ▸ job, s, h, u⟩
          else none
        else none
      | _ => none
  else none

/-- Use the ordinary term-guided traversal with one extension step. -/
def definition? (ext : ∀ ns, Step b.world ns (code ns) (ok ns)) (fuel : Nat) :
    Option (Definition b path sig code ok) :=
  definitionWith? b path sig code ok (fun _ ns => read b.world ns (code ns) (ok ns) (ext ns) fuel)

/-- Check a definition using ordinary forms only. -/
def ordinaryDefinition? (fuel : Nat) :=
  definition? b path sig (X := fun _ => ordinary sig.params) (fun _ => noForms)
    (fun _ => fun {_ _ _} _ _ => True) (fun ns _ => decline b.world ns _ _) fuel

variable {b path sig code ok}

/-- A single checked body can be interpreted at every type assignment
where the extension profiles have their designated meanings. -/
theorem Definition.denotes (u : Definition b path sig code ok) (δ : TyEnv sig.params.length) :
    letI := start.types
    let M := b.world.runtimeAt b.files.extension.types_eq
    ∀ (meaning : Handler (X u.ns) (Site.Value δ)),
      M.reduct b.world.data = Data.model → M.reduct b.world.lists = Lists.model →
      Realizes M δ (code u.ns) (ok u.ns) meaning →
      u.value.apply δ = u.result.tree.denote M δ meaning (fun i => i.elim0) := by
  intro M meaning data lists h
  exact (u.value.saved_eq u.available δ).symm.trans
    (congrFun (u.result.eval data lists h) (fun i => i.elim0))

end Silmaril.Logic.Lem.Reconstruction.Expression.Read
