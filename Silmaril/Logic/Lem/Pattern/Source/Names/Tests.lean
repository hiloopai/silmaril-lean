module

import Silmaril.Logic.Lem.NameRestriction.Declarations
import Silmaril.Logic.Lem.Pattern.Source.Names.Thms
import Silmaril.Logic.Lem.Pattern.Source.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Reconstruct an original pattern with an unused, restricted field -/

namespace Silmaril.Logic.Lem.Pattern.Source.NamesTests
open Core Elaboration Reconstruction.Expression
open scoped Shallow

private def files := lem_files% [
  "base.lem" => "type t [name = \"x\"] = | X",
  "use.lem" => "import Base type u = Base.t
    val pick : u * bool -> bool
    let pick = function (_,true) -> true | ((xyz : u),b) -> b end"]
private def d := lem_standard% files .hol
private def rs := d.development.exports.flatMap (·.2.restrictions)

private def shapeOK {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
    {ps ls : List String} {R : Resolver M ps.length} {Γ : Ctx ps.length ls.length}
    {get : Lookup F} {ns e t} : Tree get ns ps (Form R) ls Γ e t → Bool
  | .form tag _ => tag.agrees ns
  | _ => false

private def readSig {t ss} (a : Standard.Linked t ss) (rules : NameRestriction.Table)
    (sig : Elaboration.Signature) : Option Bool :=
  let p := a.prepared
  let w := a.development.world
  have hr : w.rules = some p.rules := a.development.files.extension.rules_eq
  have hd : w.types = p.types := a.development.files.extension.types_eq
  let view := fun ns => resolver p (.refl _) w hr hd ns sig.params
  (Read.definition? a.development ["Use","pick"] sig
    (fun ns => code (R := view ns) (w.listsIncludes hr rfl)) (fun _ => named rules)
    (fun ns => (withNames rules (standard p (.refl _) w hr hd ns sig.params p.hooks)).step) 4).map
    fun u => shapeOK (ps := sig.params) (R := view u.ns) u.result.tree

private def read? {t ss} (a : Standard.Linked t ss) (rules : NameRestriction.Table) : Option Bool :=
  a.development.files.jobs.findSome? fun
    | .definition ["Use","pick"] _ (some sig) _ => readSig a rules sig
    | _ => none

example : rs = [(["Base","t"], .begins ['x'])] := by lem_rfl
example : read? d rs = some true := by lem_rfl
example : read? d [(["Base","t"], .begins ['z'])] = none := by lem_rfl

-- Inspect the simultaneous publication after a subsequent import.
namespace Published
open NameRestriction
private def src := lem_files% [
  "base.lem" => "type t [name = \"x\"] = | X",
  "use.lem" => "open import Base type u = t let ((xyz : u),flag) = (X,true)",
  "client.lem" => "open import Use let result = flag"]
private def run := lem_standard% src .hol
private def use? := run.development.files.jobs.findSome? fun
  | .install s ⟨_,.value (.plain ts b)⟩ pub => some (s,ts,b,pub)
  | _ => none
private def job := use?.get (by lem_rfl)
private def flag := lem_export% run.development ["Client","result"] ⟨0,.bool⟩

example : flag.apply Fin.elim0 = true := by lem_rfl
example : job.2.2.2.values = ["flag","xyz"] := by lem_rfl
example : PatternOK [(["Base","t"], .begins ['x'])] job.1
    (.value (.plain job.2.1 job.2.2.1)) job.2.2.2 run.development.world := by
  refine ⟨_,_,rfl,?_,?_,?_,?_⟩
  · lem_rfl
  · lem_rfl
  · lem_rfl
  · decide +kernel
example : ¬ExportAllowed [(["Base","t"], .begins ['z'])] job.1 run.development.world "xyz" :=
  by decide +kernel
end Published

run_elab do
  for name in [``Arms.named_iff, ``Arms.named_bindings, ``Form.named_of_safe,
      ``named_licensed, ``named_realizes, ``NameRestriction.input_rows, ``NameRestriction.parameter_rows] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Pattern.Source.NamesTests
