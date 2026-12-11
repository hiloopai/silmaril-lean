module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Thms
import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all CollectionInput
meta import Lean.Util.CollectAxioms

/-! # Kernel replay of the named laws with reduced imports

`collection_roots.py --check kernel` generates CollectionInput from the pinned sources.
The last proofs let the kernel compare complete typed sentences directly. This avoids
reducing the symbol comparator on numeral payloads during conversion.
-/

namespace Silmaril.Logic.Lem.Tests.Collections
open Core Elaboration Library.Collections Client.Schemas
open scoped Shallow
set_option maxRecDepth 60000

noncomputable section
variable (isa : Bool)

private def target : Surface.Target := if isa then .isabelle else .hol
private def prepared := Shallow.success
  (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)
private def linked := files.start (prepared isa).val (by cases isa <;> lem_rfl)

private theorem linked_ok :
    Standard.linkSources (target isa) _ (profile := Standard.mathematical (target isa)) = .ok (linked isa) :=
  files.start_standard_ok (prepared isa).property _

private def law := prove? (linked isa).development (standard (linked isa))
private def literal := Literals.prove? (linked isa).development (standard (linked isa))
  (Literals.codec (linked isa).prepared (linked isa).development (.refl _))

private def reflLaw := (law isa .refl).get (by cases isa <;> lem_rfl)
private def irreflLaw := (law isa .irrefl).get (by cases isa <;> lem_rfl)
private def strictLaw := (law isa .strict).get (by cases isa <;> lem_rfl)
private def unionLaw := (law isa (.pointwise .union)).get (by cases isa <;> lem_rfl)
private def interLaw := (law isa (.pointwise .inter)).get (by cases isa <;> lem_rfl)
private def diffLaw := (law isa (.pointwise .diff)).get (by cases isa <;> lem_rfl)
private def univLaw := (law false .univ).get (by lem_rfl)
private def univ0 := (literal false .universal ["Set_extra", "in_univ_0"]).get (by lem_rfl)
private def subset1 := (literal isa .subset ["Set", "isSubsetOf_1"]).get (by cases isa <;> lem_rfl)

namespace ByPosition

variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss)

abbrev Valid := {s : Sentence d.development.world.frag // s.holds (Development.runtime d.development.world)}

private def select? (site : Key) (q : Sentence d.development.world.frag) : Option (Valid d) := do
  let b := d.development
  let k := Literals.codec d.prepared b (.refl _)
  let L := logic d.prepared b
  let some (.app (.app (.app _ dict) _) y) := Literals.body? q | none
  let dm ← dict.check Fin.elim0 .bool
  let xs ← Literals.display? y
  match site with
  | ["Set", "in_1"] | ["Set", "in_4"] =>
    let m ← symbol? b.world .member
    let n := if site == ["Set", "in_1"] then 2 else 0
    if h : b.files.jobs.any (Client.installs .member) ∧ n < xs.length then
      let v := xs[n]'h.2
      return ⟨Literals.formula (Literals.test m .nat dm v (Literals.display L k xs)),
        Literals.member_valid b (standard d) k m h.1 dm xs v (List.getElem_mem h.2)⟩
    else none
  | ["Set", "isSubsetOf_2"] | ["Set", "isSubsetOf_3"] =>
    let z ← symbol? b.world .subset
    let ys := if site == ["Set", "isSubsetOf_2"] then xs else (xs.drop 1).reverse
    have sub : ys ⊆ xs := by
      unfold ys
      split
      · exact List.Subset.refl _
      · intro a ha
        exact List.mem_of_mem_drop (List.mem_reverse.mp ha)
    if h : b.files.jobs.any (Client.installs .subset) then
      return ⟨Literals.formula (Literals.included z dm (Literals.display L k ys) (Literals.display L k xs)),
        Literals.subset_valid b (standard d) k z h dm ys xs sub⟩
    else none
  | _ => none

def candidate (site : Key) (q : Sentence d.development.world.frag) : Option (Valid d) :=
  match site with
  | ["Set_extra", "choose_3"] => Literals.rule? d.development (standard d)
      (Literals.codec d.prepared d.development (.refl _)) .choice q
  | ["Set_extra", "in_univ_1"] => Literals.rule? d.development (standard d)
      (Literals.codec d.prepared d.development (.refl _)) .universal q
  | _ => select? d site q

variable (site : Key) (h : (d.development.obligation? site).isSome)

def goal := Shallow.namedObligation d.development site h
def read := candidate d site (goal d site h).claim.sentence

def prove (ok : (read d site h).isSome)
    (body : (goal d site h).claim.sentence = ((read d site h).get ok).val) : Certificate d.development site :=
  ⟨goal d site h, by
    change (goal d site h).claim.sentence.holds (Development.runtime d.development.world)
    rw [body]
    exact ((read d site h).get ok).property⟩

end ByPosition

-- The three conversion checks establish lookup, availability of the
-- independent template and exact equality with the linked sentence.
private def membership1 := ByPosition.prove (linked isa) ["Set", "in_1"]
  (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl)
private def membership4 := ByPosition.prove (linked isa) ["Set", "in_4"]
  (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl)
private def subset2 := ByPosition.prove (linked isa) ["Set", "isSubsetOf_2"]
  (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl)
private def subset3 := ByPosition.prove (linked isa) ["Set", "isSubsetOf_3"]
  (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl)
private def choice3 := ByPosition.prove (linked isa) ["Set_extra", "choose_3"]
  (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl)
private def univ1 := ByPosition.prove (linked false) ["Set_extra", "in_univ_1"]
  (by lem_rfl) (by lem_rfl) (by lem_rfl)

attribute [local irreducible] linked

private abbrev Proved := Σ k, Certificate (linked isa).development k

private def universalLaws : (i : Bool) → List (Proved i)
  | false => [⟨_, univ0⟩, ⟨_, univ1⟩, ⟨_, univLaw⟩]
  | true => []

private def certificates : List (Proved isa) :=
  [⟨_, membership1 isa⟩, ⟨_, membership4 isa⟩, ⟨_, unionLaw isa⟩,
   ⟨_, subset1 isa⟩, ⟨_, subset2 isa⟩, ⟨_, subset3 isa⟩, ⟨_, reflLaw isa⟩,
   ⟨_, irreflLaw isa⟩, ⟨_, strictLaw isa⟩, ⟨_, diffLaw isa⟩, ⟨_, interLaw isa⟩,
   ⟨_, choice3 isa⟩] ++ universalLaws isa

private def keys := (linked isa).development.obligations.map (·.key)

-- In this batch every selected claim is covered, in source order.
private theorem inventory : keys isa = (certificates isa).map Sigma.fst := by cases isa <;> lem_rfl

private theorem covered (key : Key) (h : key ∈ keys isa) :
    Nonempty (Certificate (linked isa).development key) := by
  rw [inventory] at h
  obtain ⟨⟨k, proof⟩, _, rfl⟩ := List.mem_map.mp h
  exact ⟨proof⟩

open Development in
private theorem isabelle_valid (key : Key) (h : key ∈ keys true) :
    ∃ q : Shallow.NamedObligation (linked true).development key,
      (isabelle.I.obj (adapted (linked true).development)).Entails ∅ (ToIsabelle.translate q.claim.sentence) :=
  (covered true key h).elim fun q => ⟨q.val, isabelle_holds q⟩

open Development in
private theorem hol4_valid (key : Key) (h : key ∈ keys false) (V : HOL4.FromLem.Family.Supply) :
    ∃ q : Shallow.NamedObligation (linked false).development key,
      ((hol4 V).I.obj (adapted (linked false).development)).Entails ∅ (HOL4.FromLem.Family.sentence V q.claim.sentence) :=
  (covered false key h).elim fun q => ⟨q.val, hol4_holds q V⟩

run_elab do
  for declaration in [``linked_ok, ``inventory, ``covered, ``isabelle_valid, ``hol4_valid] do
    for ax in ← Lean.collectAxioms declaration do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {declaration}"

end
end Silmaril.Logic.Lem.Tests.Collections
