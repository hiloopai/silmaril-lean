module

import Silmaril.Logic.Lem.Numeric.Source.Whole.Opening
import Silmaril.Logic.Lem.Numeric.Source.Whole.Read
import Silmaril.Logic.Lem.Numeric.Source.Whole.Models
import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Original numeric jobs and all-size equations on both Standard selections -/

namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Tests
open scoped Shallow
open Reconstruction.Whole (BatchTree)
open Elaboration (buildWith Hooks World)
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

private def files := lem_files% [
  "use.lem" => "import Lib
module Q = Lib.N
let copied xs = fun ys -> Q.head xs ys",
  "lib.lem" => "module N = struct
val first [`head`] : forall 'a ''n. ''n >= 1 => vector 'a ''n -> bool -> 'a
let first xs flag = xs.[0]
end"]

private def checked := files.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem accepts :
    let a := checked ht
    ∃ x : BatchTree (profile a.prepared) a.prepared.rules.target a.source.inputs
      (Reconstruction.eraseBuild a.development), x.Matches (alignment a.prepared) :=
  (reader (checked ht).prepared).covers _ rfl (by rcases ht with rfl | rfl <;> lem_rfl)

private def classes := lem_files% ["pred.lem" => "
class (C 'a) val keep : 'a -> bool end
instance (C bool) let keep x = x end"]

private def client := lem_files% ["client.lem" => "open import Pred
val ok : forall 'a ''n. C 'a; ''n >= 1 => vector 'a ''n -> bool
let ok v = keep v.[0]"]

private def pattern := lem_files% ["client.lem" => "open import Pred
val ok : forall 'a ''n. C 'a; ''n >= 1 => vector 'a (''n + 2) -> bool
let ok [| [|x|] (mid : vector 'a ''n) [|_|] |] = if keep x then keep mid.[0] else false"]

private def input (structured : Bool) := if structured then pattern.val else client.val

private def base := classes.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

private def next (fs : List Surface.File) :=
  let a := base ht
  buildWith a.prepared.rules.target a.development.exports a.development.world
    (Hooks.forward (w := World.start a.prepared.rules a.prepared.types) a.prepared.hooks a.development.files.extension)
    fs.length fs

private def mixed (structured : Bool) := (Shallow.success (next ht (input structured))
  (by cases structured <;> rcases ht with rfl | rfl <;> lem_rfl)).val

/-- The same all-size result for an ordinary binder and a symbolic
vector pattern with a variable-width middle segment. -/
private theorem qualified (structured : Bool) :
    ∃ x : BatchTree (profile (base ht).prepared) (base ht).prepared.rules.target (input structured)
      (Reconstruction.eraseBuild (mixed ht structured)), x.Matches (alignment (base ht).prepared) :=
  (reader (base ht).prepared).covers _ (base ht).development.files.extension.rules_eq
    (by cases structured <;> rcases ht with rfl | rfl <;> lem_rfl)

/-- Include the original class and dictionary definition in the same
whole-source certificate as the constrained family. -/
private theorem qualifiedBatch (structured : Bool) :
    let a := base ht
    let b := a.development.append (mixed ht structured)
    let alg := (alignment a.prepared).union (Classes.Reconstruction.Declarations.law a.prepared.classes)
    ∃ x : BatchTree _ a.prepared.rules.target (a.source.inputs ++ input structured) (Reconstruction.eraseBuild b),
      x.Matches alg :=
  let a := base ht
  let num := (reader a.prepared).atTypes a.prepared.types
  let all := num.union (Classes.Reconstruction.Declarations.installReader a.prepared)
  all.covers _ rfl rfl (by cases structured <;> rcases ht with rfl | rfl <;> lem_rfl)

private def jobs (js : List Elaboration.Job) :=
  js.filterMap fun
    | .install _ d p => some (site d p, p.families, (Reconstruction.Whole.operands d.val).length)
    | _ => none

example : jobs (checked ht).development.files.jobs =
    [(true, [], 0), (true, ["first"], 1), (true, ["copied"], 1)] := by
  rcases ht with rfl | rfl <;> lem_rfl

example (structured : Bool) : jobs (mixed ht structured).files.jobs = [(true, [], 0), (true, ["ok"], 1)] := by
  cases structured <;> rcases ht with rfl | rfl <;> lem_rfl

/-- The numeric reader must decline the preceding class installations. -/
example : ((reader (base ht).prepared).files? (base ht).development.files rfl).isNone := by
  rcases ht with rfl | rfl <;> lem_rfl

private def nominal := lem_files% [
  "box.lem" => "type box ''w = Box of vector bool ''w",
  "client.lem" => "open import Box
val pack : forall ''w. vector bool (1 + ''w) -> box ''w
let pack [| [|_|] (xs : vector bool ''w) |] = Box xs"]

private def boxes := nominal.standard t (by rcases ht with rfl | rfl <;> lem_rfl)

/-- The constructor allocation and the captured family need different
contracts at the same policy and carrier assignment. -/
private theorem combined :
    let a := boxes ht
    let alg := (Reconstruction.Whole.Datatypes.alignment a.prepared.groups).union
      (alignment a.prepared).install
    ∃ x : BatchTree _ a.prepared.rules.target a.source.inputs (Reconstruction.eraseBuild a.development),
      x.Matches alg :=
  let a := boxes ht
  let left := (Reconstruction.Whole.Datatypes.reader a.prepared).atTypes a.prepared.types
  let right := (reader a.prepared).atTypes a.prepared.types
  (left.union right.install).covers _ rfl rfl (by rcases ht with rfl | rfl <;> lem_rfl)

example : jobs (boxes ht).development.files.jobs =
    [(false, ["Box"], 0), (true, [], 0), (true, ["pack"], 1)] := by
  rcases ht with rfl | rfl <;> lem_rfl

private def bad := lem_files% ["bad.lem" => "
val bad : forall ''n. ''n = 0, ''n >= 1 => vector bool ''n -> bool
let bad v = v.[0]"]

private def badScheme? : Option Surface.Scheme := do
  let d ← (← bad.val.head?).decls.head?
  match d.val with | .spec _ _ ty => some ty | _ => none

private def badScheme := badScheme?.get (by lem_rfl)
private def badRanges := (badScheme.quant.getD ⟨[], [], []⟩).ranges

/-- The actual written conjunction has no solution, independently of
the sufficient witness search used during linking. -/
private theorem inconsistent {sig} (exactRanges : WrittenDomain badScheme sig) : ¬ Populated sig := by
  rintro ⟨ν, ok⟩
  have get (i : Fin badRanges.length) := (exactRanges ν).mp ok _ (badRanges.get_mem i)
  have zero : Meaning.named sig.params.sizes ν "n" = 0 := get (0 : Fin 2)
  have pos : Meaning.named sig.params.sizes ν "n" ≥ 1 := get (1 : Fin 2)
  omega

include ht in
private theorem rejected : (Standard.linkFiles t bad.val).toOption.isNone := by
  rcases ht with rfl | rfl <;> lem_rfl

run_cmd do
  for n in [``Standard.Prepared.familyBinding, ``Standard.Prepared.familySpec, ``captureDomain_eq, ``open_body, ``Prefix.recloses,
      ``Meaning.Number.closedAt, ``of_rule, ``linked, ``read_iff, ``Ready.includeIn, ``contract_domain,
      ``impossible, ``Adapter.Constrained.Signature.dictionaryEquiv_apply, ``Clause.equation,
      ``Binding.computes_iff, ``Binding.reference, ``Binding.unique, ``Matches.pinned,
      ``accepts, ``qualified, ``qualifiedBatch, ``combined, ``inconsistent, ``rejected] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Whole.Tests
