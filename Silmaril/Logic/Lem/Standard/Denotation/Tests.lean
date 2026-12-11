module

import all Silmaril.Logic.Lem.Standard.Denotation.External
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
meta import Lean.Util.CollectAxioms

/-! # Open models of actual Lem installations -/

namespace Silmaril.Logic.Lem.Standard.Denotation.Tests
open Core Elaboration CrossTarget.Scheduled Development
open scoped Shallow
set_option maxRecDepth 60000

private def files := lem_files% [
  "num.lem" => "val natAdd : nat -> nat -> nat",
  "item.lem" => "import Num
class (Label 'a) val label : 'a -> nat end
val measure : forall 'a. Label 'a => 'a -> nat
let measure x = label x",
  "client.lem" => "import Num
open import Item
val pair : forall 'a. Label 'a => ('a * bool) -> nat
let pair (x,b) = Num.natAdd (measure x) (measure x)"]

private def d := CrossTarget.Spine.standard (lem_standard% files .hol)
private def i := CrossTarget.Spine.standard (lem_standard% files .isabelle)
attribute [local irreducible] d i

private def checked {t ss} (s : CrossTarget.Spine t ss) (k : Key) : Option Bool := do
  let some a := origin? s k | none
  let .ok o := a.check | none
  return o.body.mixed

private theorem direct : checked d ["Item", "measure"] = some false := by lem_rfl
private theorem mixed : checked d ["Client", "pair"] = some true := by lem_rfl
private theorem both : checked i ["Item", "measure"] = some false ∧ checked i ["Client", "pair"] = some true :=
  ⟨by lem_rfl, by lem_rfl⟩

private def a : Origin d ["Item", "measure"] := (origin? d ["Item", "measure"]).get (by lem_rfl)
private def o : Original a := a.check.toOption.get (by lem_rfl)
private def start := World.start d.policy d.types
private def imports : Contract start.frag := ⟨{runtime start, generic start .unit}, ∅⟩

private theorem onlyDefinitions : installs d.development.files.extension = false := by lem_rfl

private theorem generic_mem {w v : World} (e : Extension w v) (C : Contract w.frag) (I : TypeModel)
    (empty : installs e = false) (h : generic w I ∈ C.admitted) :
    generic v I ∈ (follow pinned e C).admitted := by
  induction e with
  | id | note | replace => exact h
  | install => cases empty
  | add _ _ _ t => exact (define_iff (define t) C _).mpr ⟨h, rfl⟩
  | comp f g hf hg =>
    obtain ⟨ef, eg⟩ := Bool.or_eq_false_iff.mp empty
    exact hg _ eg (hf C ef h)

private def intended : (linked d.development pinned imports).Model :=
  ⟨runtime d.world, (runtime_admitted d.development.files.extension imports).mpr ⟨.inl rfl, fun _ h => h.elim⟩⟩

private def changed : (linked d.development pinned imports).Model :=
  ⟨generic d.world .unit, generic_mem d.development.files.extension imports .unit onlyDefinitions ⟨.inr rfl, fun _ h => h.elim⟩⟩

private theorem intended_data : HasData d.world intended.val := d.world.dataLaw (by lem_rfl)
private theorem changed_data : HasData d.world changed.val := by lem_rfl

private theorem same_source :
    ∃ r : RHS o.source o.body.mixed, r.Agrees intended.val ∧ r.Agrees changed.val := by
  obtain ⟨r, h⟩ := qualified o
  exact ⟨r, h pinned imports intended intended_data, h pinned imports changed changed_data⟩

private theorem different : runtime start ≠ generic start .unit := by
  intro eq
  have h := congrArg (fun N : Interpretation start.frag => @Val 0 N.types Fin.elim0 Library.Scalar.string) eq
  have left : @Val 0 start.types Fin.elim0 Library.Scalar.string = List UInt8 := by lem_rfl
  have same : List UInt8 = Unit := left.symm.trans h
  have sub : Subsingleton (List UInt8) := same.symm ▸ (inferInstance : Subsingleton Unit)
  cases sub.elim ([] : List UInt8) [0]

private abbrev Measure (α : Type) := ((α → Nat) × Bool) → α → Nat
private def read {t ss k} {d : CrossTarget.Spine t ss} (a : Origin d k) (N : Interpretation d.world.frag)
    (T : HOL.Pointed) (h : @Val _ N.types (fun _ => T) a.q.lower.body = Measure T.carrier) :=
  cast h (N.terms _ a.final (fun _ => T))

private theorem actual (T : HOL.Pointed) (f : T.carrier → Nat) x :
    read a intended.val T (by lem_rfl) (f, true) x = f x := by lem_rfl
private theorem other (T : HOL.Pointed) (f : T.carrier → Nat) x :
    read a changed.val T (by lem_rfl) (f, false) x = f x := by lem_rfl

private def pair := (origin? d ["Client", "pair"]).get (by lem_rfl)
private def opair := pair.check.toOption.get (by lem_rfl)
private theorem same_pair :
    ∃ r : RHS opair.source opair.body.mixed, r.Agrees intended.val ∧ r.Agrees changed.val := by
  obtain ⟨r, h⟩ := qualified opair
  exact ⟨r, h pinned imports intended intended_data, h pinned imports changed changed_data⟩

private abbrev Pair := ((Bool → Nat) × Bool) → (Bool × Bool) → Nat
private def call {t ss k} {d : CrossTarget.Spine t ss} (a : Origin d k) (N : Interpretation d.world.frag)
    (h : @Val _ N.types (fun _ => ⟨Bool, false⟩) a.q.lower.body = Pair) : Nat :=
  cast h (N.terms _ a.final (fun _ => ⟨Bool, false⟩)) (fun _ => 1, true) (false, true)

#guard call pair intended.val (by lem_rfl) == 2
#guard call pair changed.val (by lem_rfl) == 0

run_elab do
  for name in [``installation, ``site_cut, ``introduction, ``published, ``Cut.inside,
      ``Cut.defined, ``Cut.primitive_iff, ``stored, ``template, ``external,
      ``data_iff, ``qualified, ``expand, ``RHS.Agrees.apply, ``direct,
      ``mixed, ``both, ``same_source, ``same_pair, ``different,
      ``actual, ``other] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.Denotation.Tests
