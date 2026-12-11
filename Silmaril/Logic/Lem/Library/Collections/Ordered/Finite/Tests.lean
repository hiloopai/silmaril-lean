module

import Silmaril.Logic.Lem.Library.Collections.Client.Arbitrary
import Silmaril.Logic.Lem.Library.Collections.Ordered.Finite.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Saved ordered import, the pinned three-element example and strict comparison -/

namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Tests
open Core Elaboration Lists.Sorting
open scoped Shallow
noncomputable section

private abbrev natEnv : TyEnv 1 := fun _ => ⟨Nat, 0⟩
private abbrev cmp : Nat → Nat → Ordering := compare

private theorem example_value {s : Set Nat} {xs : List Nat}
    (en : Sets.Enumerates s xs) (pw : xs.Pairwise (R (strict cmp))) :
    finite (natEnv 0) (strict cmp) (Sets.char s) = xs := by
  have fin : s.Finite := Sets.enumerates_iff.mp ⟨_, en⟩
  have e := (ordered_unique fin (strict_weak cmp)).mp ⟨en, pw⟩
  simp [finite, fin, ← e]

private theorem three : finite (natEnv 0) (strict cmp) (Sets.char {6,1,2}) = [1,2,6] :=
  example_value ⟨by decide, by simp [or_comm, or_assoc]⟩ (by decide)

example : Client.Arbitrary.run finite natEnv (strict cmp) (Sets.char {6,1,2}) = [1,2,6] := by
  rw [Client.Arbitrary.run_eq]; exact three

example : setCompareBy (Client.Arbitrary.run finite natEnv) cmp
    (Sets.char {6,1,2}) (Sets.char {1,3}) = .lt := by
  have e : finite (natEnv 0) (strict cmp) (Sets.char {1,3}) = [1,3] :=
    example_value ⟨by decide, by simp⟩ (by decide)
  rw [Client.Arbitrary.run_eq, setCompareBy, three, e]; decide

example : Std.TransCmp (setCompareBy (finite (natEnv 0)) cmp) :=
  compare_trans (A := natEnv 0) cmp _

example (u v : Nat → Bool) (hu : (Sets.elements u).Finite) (hv : (Sets.elements v).Finite) :
    setCompareBy (finite (natEnv 0)) cmp u v = .eq ↔ u = v :=
  finite_compare_eq (A := natEnv 0) u v cmp hu hv

-- The very same export may duplicate elements and return nonmembers.
example : ∃ arb, Client.Arbitrary.run arb natEnv (strict cmp) (Sets.char {6}) = [0,0] := by
  obtain ⟨arb, h⟩ := arbitrary_at (A := natEnv 0) (fun _ _ => [0,0])
  exact ⟨arb, by rw [Client.Arbitrary.run_eq, h]⟩

-- A comparator tying distinct elements leaves Isabelle more than one candidate.
example : let tied := fun (_ _ : Bool) => true
    [false,true] ∈ candidates tied Set.univ ∧ [true,false] ∈ candidates tied Set.univ := by
  constructor
  · exact ⟨[false,true], ⟨by decide, by simp⟩, by simp [R]⟩
  · exact ⟨[true,false], ⟨by decide, by simp⟩, by simp [R]⟩

private def expected {t r D fs} (d : DevelopmentWith r D fs)
    (lib : Supply D) (part : Component (rules lib t) r D) (has : (lib .ordered).isSome) :
    Body d.world.frag Op.ordered.profile.lower :=
  letI := D
  let i := includeThrough (part.includes (w := d.world) d.files.extension.rules_eq d.files.extension.types_eq)
    (Basis.onSelf (model lib))
  (body lib .ordered has).map i.hom

private def holBody (p : Standard.Prepared .hol) (arb : Arbitrary) {fs}
    (d : DevelopmentWith (policy p arb) p.types fs) :=
  expected d (supply p arb) (Component.left (a := rules (supply p arb) .hol) (b := p.rules) rfl)
    (by rw [ordered]; rfl)

example (arb : Arbitrary) :
    let d := (Client.Arbitrary.linked arb).development
    (d.world.bodyAt Op.ordered.slot.key).map (·.expansion) = some ⟨_, holBody _ arb d⟩ := by lem_rfl

private def isaPlan := (Shallow.success
  (Standard.prepare .isabelle Client.Arbitrary.files.val (profile := Standard.mathematical .isabelle))
  (by lem_rfl)).val

private def isa := Client.Arbitrary.files.start isaPlan (by lem_rfl)

private def isaBody (p : Standard.Prepared .isabelle) {fs} (d : DevelopmentWith p.rules p.types fs)
    (has : (p.collections .ordered).isSome) :=
  let lib := (Component.right (a := Standard.siteRules .isabelle) (b := p.libraryRules) rfl).trans p.cataloguePart
  let h : (p.printerRules.union p.wordRules p.selected.symm).target = (rules p.collections .isabelle).target := rfl
  expected d p.collections ((Component.right h).trans lib) has

example : (isa.development.world.bodyAt Op.ordered.slot.key).map (·.expansion) =
    some ⟨_, isaBody isa.prepared isa.development (by lem_rfl)⟩ := by lem_rfl

private def isaRef :=
  (Shallow.value? isa.development ["Client", "toOrderedListBy"] Op.ordered.profile.lower).get (by lem_rfl)

attribute [local irreducible] isa isaRef

private theorem same {s t : Set Nat} (e : s = t) (fin : t.Finite) (p : Nat → Nat → Bool) :
    Sets.ordered (e.symm ▸ fin) p = Sets.ordered fin p := by cases e; rfl

private theorem isa_eq (s : Set Nat) (fin : s.Finite) (p : Nat → Nat → Bool) :
    isaRef.apply natEnv p (isa.prepared.carriers.encode natEnv (.param 0) s) = Sets.ordered fin p := by
  have h := shallow_isabelle isa (by lem_rfl) isaRef (by lem_rfl) natEnv p
    (isa.prepared.carriers.encode natEnv (.param 0) s)
  have eq : isa.prepared.carriers.elts natEnv (.param 0) (isa.prepared.carriers.encode natEnv (.param 0) s) = s :=
    isa.prepared.carriers.elts_encode natEnv (.param 0) s
  exact (h _).trans (same eq fin p)

example : isaRef.apply natEnv (weak cmp)
    (isa.prepared.carriers.encode natEnv (.param 0) ({6,1,2} : Set Nat)) = ([1,2,6] : List Nat) := by
  have fin : ({6,1,2} : Set Nat).Finite := by simp
  refine (isa_eq _ fin (weak cmp)).trans ?_
  rw [← ordered_eq fin (strict_weak cmp)]
  change Sets.ordered fin (strict cmp) = ([1,2,6] : List Nat)
  simpa [finite, fin] using three

end
end Silmaril.Logic.Lem.Library.Collections.Ordered.Tests
