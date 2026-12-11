module

import Silmaril.Logic.Lem.Pattern.Source.Matrix.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
meta import Lean.Util.CollectAxioms

/-! # Reconstructing a local function with a captured triple and two distinct payload types -/

namespace Silmaril.Logic.Lem.Pattern.Source.Matrix.Tests
open Core Elaboration Reconstruction.Expression.Read
open scoped Shallow
set_option maxRecDepth 48000
set_option Elab.async false

private def files := lem_files% ["trial.lem" => "type triple = bool * bool * bool
type fault_setgen =
    One of (bool * (triple -> list bool))
  | Two of (bool * (triple -> list (bool * bool)))
val first : forall 'a. ('a -> bool) -> list 'a -> bool
let first f xs = match xs with [] -> true | x::_ -> f x end
val isnull : forall 'a. list 'a -> bool
let isnull xs = match xs with [] -> true | _::_ -> false end
let each_empty faults_list X =
    let faults_empty f =
      match f with
        One (_name,setgen) -> isnull (setgen X)
      | Two (_name,setgen) -> isnull (setgen X) end in
    first faults_empty faults_list"]

private def d (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private abbrev gen : Ty 0 := .named ⟨["Trial"], "fault_setgen", 0, 0⟩ Datatype.Adapter.anchor (fun _ => .bool)
private abbrev triple : Ty 0 := .prod .bool (.prod .bool .bool)
private abbrev sig : Elaboration.Signature := ⟨[],.arr (.list gen) (.arr triple .bool)⟩

private def found (isa : Bool) := Combined.public? (d isa) ["Trial", "each_empty"] sig 32
#guard [false, true].all fun b => (found b).isSome
private def recovered (isa : Bool) := (found isa).get (by cases isa <;> lem_rfl)

private theorem empty (isa : Bool) (x : Bool × Bool × Bool) :
    Combined.denote (recovered isa) Fin.elim0 [] x = true := by
  rw [← Combined.denotes]
  cases isa <;> lem_rfl

-- Every tag and every use must describe the original saved matrix.
private def edits := lem_files% ["edit.lem" => "
let dropped faults_list X = let faults_empty f = match f with
  One (_name,setgen) -> isnull (setgen X) end in first faults_empty faults_list
let swapped faults_list X = let faults_empty f = match f with
  Two (_name,setgen) -> isnull (setgen X)
| One (_name,setgen) -> isnull (setgen X) end in first faults_empty faults_list
let changed faults_list X = let faults_empty f = match f with
  One (_name,setgen) -> isnull (setgen X)
| Two (_name,setgen) -> isnull (setgen ghost) end in first faults_empty faults_list"]

private def altered (isa : Bool) : Option (List Bool) := do
  let c := recovered isa
  let f ← edits.val.head?
  f.decls.mapM fun decl => do
    let .value (.plain _ b) := decl.val | none
    let (_, e) ← bindingRhs b
    return (Combined.reader (d isa) [] c.ns 32 [] Fin.elim0 e.val (c.value.saved c.available)).isSome

#guard [false, true].all fun b => altered b == some [false, false, false]

private def calls (isa : Bool) (grouped : Bool) : Bool := Id.run do
  let X := if grouped then "(false,true,true)" else "(false,(true,true))"
  let .ok use := parseSources [("use.lem", "open import Trial
val nonempty : triple -> list bool
let nonempty x = [true]
val zero : triple -> list (bool * bool)
let zero x = []
let left = each_empty [One (true,nonempty)] " ++ X ++ "
let right = each_empty [Two (false,zero)] " ++ X)] | return false
  let result := linkAfter (d isa).prepared.hooks (d isa).development use
  match result with
  | .error e => return !grouped && e.message.contains "grouping"
  | .ok u =>
    let some l := Shallow.value? u ["Use","left"] ⟨0, .bool⟩ | return false
    let some r := Shallow.value? u ["Use","right"] ⟨0, .bool⟩ | return false
    return grouped && !(l.apply Fin.elim0 : Bool) && (r.apply Fin.elim0 : Bool)

#guard [false, true].all fun b => calls b true && calls b false

run_cmd do
  for name in [``Matrix.boundInput_bind, ``Matrix.body_compile, ``Matrix.head_compileWith, ``recovered, ``empty] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end Silmaril.Logic.Lem.Pattern.Source.Matrix.Tests
