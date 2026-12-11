module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Indreln.Source.Separate.Standard
import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Thms
import Silmaril.Logic.Lem.Standard.Thms
meta import Lean.Util.CollectAxioms

/-! # Kernel-checked relation installations across separate declarations and files -/

namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Tests
open Elaboration Reconstruction
open scoped Shallow
set_option maxRecDepth 32768

private def files := lem_files% ["use.lem" => "
import Probe
let v = Probe.Q false
assert result : v",
  "probe.lem" => "
indreln [P : bool -> bool witness type W; check pc;]
one : forall. true ==> P true
let first = P true
indreln [Q : bool -> bool witness type V; check qc;]
pair : forall. P first && P true ==> Q false
indreln [R : bool -> bool]
last : forall. true ==> R true"]

private def level : String → Nat := fun _ => 0
private def hints (_ : Surface.Rule) : Option Surface.Ty := some ⟨default, .app ⟨⟨default, "bool"⟩, []⟩ []⟩
private def joint {t} (p : Prepared t) := (policy t p.codec).union ((Mapped.policy t level).union p.standard.rules rfl) rfl

private def ordered : List Job → Bool
  | [.install _ a _, .definition x .., .install _ b _, .install _ c _, .definition y .., .claim z ..] =>
    [a, b, c].map (fun d => (Whole.operands d.val).length) == [2, 2, 2] &&
    x == ["Probe", "first"] && y == ["Use", "v"] && z == ["Use", "result"]
  | _ => false

private def Accepted (t : Surface.Target) : Prop :=
  ∃ (p : Prepared t) (b : DevelopmentWith (joint p) p.standard.types files.val),
    (ordered b.files.jobs ∧ p.family.slots.map (fun k => k.2.count) = [0, 2]) ∧
    Nonempty (Development.adapted b).Model ∧
    Whole.ChainReady (alternatives t p.codec level) (eraseFiles b.files) ∧
    Standard.Denotation.Whole.Justified (alternatives t p.codec level)
      (selectedMeaning t p.codec level) b Development.pinned

private noncomputable def accepted? (t : Surface.Target) : Option (PLift (Accepted t)) := do
  let some p := (prepare t files.val ["Probe"] hints {predicates? := some Standard.fullPredicates}).toOption | none
  let base := Mapped.extend level p.supply (fun _ _ => false) hints p.standard.adapter
  let hooks := (extend p.codec p.supply.predicates hints base).hooks
  let some b := (linkFilesWith _ _ hooks files.val).toOption | none
  let ⟨all⟩ ← (combined p.standard.ownsRelations level p.codec).files? b.files rfl
  if order : ordered b.files.jobs ∧ p.family.slots.map (fun k => k.2.count) = [0, 2] then
    return ⟨⟨p, b, order, ⟨Development.adaptedModel b⟩, all,
      Standard.Denotation.Whole.aligned all (fun _ h => input h)⟩⟩
  else none

private theorem both (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) : Accepted t :=
  ((accepted? t).get (by rcases ht with rfl | rfl <;> lem_rfl)).down

run_elab do
  for n in [``both, ``Evidence.tree_at, ``Evidence.least, ``Evidence.reduct, ``Evidence.canonical,
      ``Evidence.fixed, ``Evidence.checker_range, ``Matches.unique, ``Evidence.expansion, ``issued,
      ``pinned_iff, ``combined, ``scheduled] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Tests
