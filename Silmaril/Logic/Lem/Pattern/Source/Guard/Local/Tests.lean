module

import Silmaril.Logic.Lem.Pattern.Source.Guard.Local.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
meta import Lean.Util.CollectAxioms

/-! # Scope and generalization in reconstructed nonrecursive local lets -/

namespace Silmaril.Logic.Lem.Pattern.Source.Guard.LocalTests
open Core Elaboration Reconstruction.Expression.Read
open scoped Shallow
set_option maxRecDepth 48000
set_option Elab.async false

-- The second tuple component sees the outer Boolean x. Only the body
-- sees the list x. In keep, f in the initializer is the second formal.
private def files := lem_files% ["use.lem" => "
val pair : bool -> list bool
let pair x = let (x,y) = ([],x) in if y then x else [y]
val call : bool -> bool
let call x = let f (x,_) z = if z then x else false in f (true,false) x
let keep = let f _ f = f in f"]

private def d (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private def pair (isa : Bool) :=
  (Combined.public? (d isa) ["Use","pair"] ⟨[],.arr .bool (.list .bool)⟩ 32).get
    (by cases isa <;> lem_rfl)
private def call (isa : Bool) :=
  (Combined.public? (d isa) ["Use","call"] ⟨[],.arr .bool .bool⟩ 32).get
    (by cases isa <;> lem_rfl)
private def keep (isa : Bool) :=
  (Combined.public? (d isa) ["Use","keep"] ⟨["a","b"],.arr (.param 0) (.arr (.param 1) (.param 1))⟩ 32).get
    (by cases isa <;> lem_rfl)

private theorem pair_eq (isa x : Bool) :
    Combined.denote (pair isa) Fin.elim0 x = if x then [] else [false] := by
  rw [← Combined.denotes]
  cases isa <;> cases x <;> lem_rfl

private theorem call_eq (isa x : Bool) : Combined.denote (call isa) Fin.elim0 x = x := by
  rw [← Combined.denotes]
  cases isa <;> cases x <;> lem_rfl

private theorem keep_eq (isa : Bool) (δ : TyEnv 2) (x : (δ 0).carrier) (y : (δ 1).carrier) :
    Combined.denote (keep isa) δ x y = y := by
  rw [← Combined.denotes]
  cases isa <;> lem_rfl

-- Changing a use cannot explain the original saved term, even in
-- the same-valued version with [false] in place of [y].
private def edits := lem_files% ["edits.lem" => "
let pair x = let (x,y) = ([],x) in if y then x else [false]
let pair x = let (x,y) = ([],true) in if y then x else [y]"]

private def altered (isa : Bool) : Option (List Bool) := do
  let c := pair isa
  let f ← edits.val.head?
  f.decls.mapM fun decl => do
    let .value (.plain _ b) := decl.val | none
    let (_, e) ← bindingRhs b
    return (Combined.reader (d isa) [] c.ns 32 [] Fin.elim0 e.val (c.value.saved c.available)).isSome

private theorem rejects (isa : Bool) : altered isa = some [false, false] := by cases isa <;> lem_rfl

-- Local bindings use one monotype. Generalization of the whole
-- declaration cannot give a local name two incompatible instances.
private def invalid := [
  "let bad = let f x = x in (f true, f [false])",
  "let bad = let (x,y) = (true,x) in y",
  "let bad = let (x,x) = (true,false) in x",
  "let bad = let f (x:bool) = f x in f true",
  "let bad = let (x,y,z) = (true,(false,true)) in y"]

#guard invalid.all fun e =>
  let ss := [("bad.lem",e)]
  (parseSources ss).isOk && [Surface.Target.hol, .isabelle].all fun t => !(Standard.linkSources t ss).isOk

run_cmd do
  for n in [``local_binding, ``eval_local_binding, ``pair_eq, ``call_eq, ``keep_eq, ``rejects] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Pattern.Source.Guard.LocalTests
