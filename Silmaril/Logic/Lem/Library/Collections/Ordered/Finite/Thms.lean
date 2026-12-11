module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Finite.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Thms
public import Silmaril.Logic.Lem.Library.Collections.Sets.Thms
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Ordered.Finite.Sorting
import Silmaril.Proofs.Logic.Lem.Library.Collections.Ordered.Finite.Isabelle

/-! # Scope of ordered conversion and comparison on finite sets -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered
open Lists.Sorting Core Elaboration

variable {A : HOL.Pointed} {α : Type} {s : Set α} {xs : List α} {p q : α → α → Bool}

/-- A single choice at this type fixes all applications, including repeated calls. -/
theorem arbitrary_at (f : FunctionAt A) : ∃ arb : Arbitrary, arb A = f := by
  classical
  exact ⟨Function.update finite A f, Function.update_self ..⟩

theorem empty_enumerates : Sets.Enumerates s [] ↔ s = ∅ := by
  simp [Sets.Enumerates, Set.ext_iff]

theorem ordered_enumerates (fin : s.Finite) : Sets.Enumerates s (Sets.ordered fin p) :=
  Proofs.permutes (Sets.enumerate_spec fin) (List.mergeSort_perm _ _)

theorem candidate_enumerates (h : xs ∈ candidates p s) : Sets.Enumerates s xs :=
  Proofs.candidate_enumerates h

theorem candidates_nonempty : (candidates p s).Nonempty ↔ s.Finite := by
  rw [candidates, Set.image_nonempty]
  exact Sets.enumerates_iff

/-- The diagonal is never tested while sorting a duplicate-free enumeration. -/
theorem ordered_eq (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y) :
    Sets.ordered fin p = Sets.ordered fin q :=
  Proofs.ordered_eq fin off

section
variable [Std.Total (R q)] [IsTrans α (R q)] [Std.Antisymm (R q)]

theorem ordered_unique (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y) :
    Sets.Enumerates s xs ∧ xs.Pairwise (R p) ↔ xs = Sets.ordered fin p :=
  Proofs.unique fin off

/-- Isabelle may start with any enumeration. Its choice is forced on this domain. -/
theorem candidates_singleton (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y) :
    candidates p s = {Sets.ordered fin p} :=
  Proofs.singleton fin off

/-- Ordinary HOL4 toOrderedList uses QSORT with the weak order and SET_TO_LIST.
The Lem body uses insertSortBy. On finite inputs neither depends on ARB. -/
theorem ordinary (fin : s.Finite) (off : ∀ x y, x ≠ y → p x y = q x y)
    (en : Sets.Enumerates s xs) :
    qsort q xs = Sets.ordered fin p ∧ insertSortBy q xs = Sets.ordered fin p := by
  rw [sort_hol]
  exact ⟨(Proofs.algorithms fin off en).2, (Proofs.algorithms fin off en).2⟩

end

/-- A single Hilbert choice must give the same answer for these two images. -/
theorem constant_candidates (s : Set α) :
    candidates (fun _ _ => false) s = candidates (fun _ _ => true) s :=
  Proofs.constant_candidates s

/-- No interpretation of Isabelle's set_choose makes merge sort implement
ordered_list_of_set for *all* comparators, even just on the two Booleans. -/
theorem no_uniform_choice (fin : (Set.univ : Set Bool).Finite) (choose : Set (List Bool) → List Bool) :
    ¬ ∀ p, Sets.ordered fin p = choose (candidates p Set.univ) := by
  intro h
  exact Proofs.disagreement fin ((h _).trans ((congrArg choose (constant_candidates _)).trans (h _).symm))

variable (cmp : α → α → Ordering)

theorem strict_weak [Std.LawfulEqCmp cmp] (x y : α) (ne : x ≠ y) :
    strict cmp x y = weak cmp x y := by
  have h : cmp x y ≠ .eq := fun e => ne (Std.LawfulEqCmp.eq_of_compare e)
  cases e : cmp x y <;> simp_all [strict, weak]

instance [Std.TransCmp cmp] : IsTrans α (R (weak cmp)) :=
  ⟨fun _ _ _ => Std.TransCmp.isLE_trans⟩

instance [Std.OrientedCmp cmp] : Std.Total (R (weak cmp)) := ⟨by
  intro a b
  change (cmp a b).isLE ∨ (cmp b a).isLE
  rw [← Std.OrientedCmp.isGE_eq_isLE]; cases cmp b a <;> decide⟩

instance [Std.OrientedCmp cmp] [Std.LawfulEqCmp cmp] : Std.Antisymm (R (weak cmp)) :=
  ⟨fun _ _ h k => Std.LawfulEqCmp.eq_of_compare (Std.OrientedCmp.isLE_antisymm h k)⟩

theorem candidate_eq [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (h : xs ∈ candidates (strict cmp) s)
    (fin : s.Finite) : xs = Sets.ordered fin (strict cmp) := by
  rwa [candidates_singleton fin (strict_weak cmp), Set.mem_singleton_iff] at h

variable (lt : A.carrier → A.carrier → Bool) (u v : A.carrier → Bool)

theorem finite_eq (fin : (Sets.elements u).Finite) : finite A lt u = Sets.ordered fin lt :=
  dite_eq_left fin

theorem infinite_eq (inf : ¬ (Sets.elements u).Finite) : finite A lt u = [] :=
  dite_eq_right inf

theorem enumerates_iff : Sets.Enumerates (Sets.elements u) (finite A lt u) ↔ (Sets.elements u).Finite := by
  refine ⟨fun en => Sets.enumerates_iff.mp ⟨_, en⟩, fun fin => ?_⟩
  rw [finite_eq lt u fin]; exact ordered_enumerates fin

/-- Pointwise criterion for agreement with the actual HOL4 function instance. -/
theorem finite_agrees_iff (f : FunctionAt A) (fin : (Sets.elements u).Finite)
    {le : A.carrier → A.carrier → Bool} [Std.Total (R le)] [IsTrans A.carrier (R le)] [Std.Antisymm (R le)]
    (off : ∀ x y, x ≠ y → lt x y = le x y) :
    f lt u = finite A lt u ↔ Sets.Enumerates (Sets.elements u) (f lt u) ∧ (f lt u).Pairwise (R lt) := by
  rw [finite_eq lt u fin, ordered_unique fin off]

theorem finite_empty : finite A lt (Sets.char ∅) = [] := by
  have en := (enumerates_iff lt (Sets.char ∅)).mpr (by simp)
  exact (en.perm (empty_enumerates.mpr (by simp))).eq_nil

theorem finite_singleton (x : A.carrier) : finite A lt (Sets.char {x}) = [x] := by
  have en := (enumerates_iff lt (Sets.char {x})).mpr (by simp)
  exact List.perm_singleton.mp (en.perm ⟨by simp, by simp⟩)

/-- Recover the supplied import through the combined rules after any later files. -/
theorem shallow_finite (b : Standard.Prepared .hol) {inputs path}
    (d : DevelopmentWith (policy b finite) b.types inputs)
    (job : d.files.jobs.any (Client.installs .ordered))
    (ref : Shallow.Value d path Op.ordered.profile.lower) (key : ref.key = Op.ordered.slot.key)
    (δ : TyEnv 1) (le : (δ 0).carrier → (δ 0).carrier → Bool) (s : @Val 1 b.types δ (set (.param 0)))
    (fin : (b.carriers.elts δ (.param 0) s).Finite) :
    ref.apply δ le s = Sets.ordered fin le := by
  have e := (imported b finite d job).shallow ref key δ (fun i => i.elim0)
  exact (congrFun (congrFun e le) s).trans (finite_eq le _ fin)

theorem isabelle_eq {D : TypeModel} (h : Carriers D) (off : Op.ordered.Value D) (δ : TyEnv 1)
    (le : (δ 0).carrier → (δ 0).carrier → Bool) (s : @Val 1 D δ (set (.param 0)))
    (fin : (h.elts δ (.param 0) s).Finite) :
    h.ordered off δ le s = value h finite δ le s :=
  (dite_eq_left fin).trans (finite_eq le _ fin).symm

theorem isabelle_import {ss} (d : Standard.Linked .isabelle ss)
    (job : d.development.files.jobs.any (Client.installs .ordered)) :
    ∃ off, Realized .ordered (d.prepared.carriers.ordered off) d.development.world.frame :=
  Proofs.isabelle_import d job

/-- Standard's Isabelle import, with no assumption about the off-domain result. -/
theorem shallow_isabelle {ss path} (d : Standard.Linked .isabelle ss)
    (job : d.development.files.jobs.any (Client.installs .ordered))
    (ref : Shallow.Value d.development path Op.ordered.profile.lower) (key : ref.key = Op.ordered.slot.key)
    (δ : TyEnv 1) (le : (δ 0).carrier → (δ 0).carrier → Bool)
    (s : @Val 1 d.prepared.types δ (set (.param 0)))
    (fin : (d.prepared.carriers.elts δ (.param 0) s).Finite) :
    ref.apply δ le s = Sets.ordered fin le := by
  obtain ⟨off, yes⟩ := isabelle_import d job
  have e := yes.shallow ref key δ (fun i => i.elim0)
  exact (congrFun (congrFun e le) s).trans (dite_eq_left fin)

variable (c : A.carrier → A.carrier → Ordering)

theorem compare_empty : setCompareBy (fun _ _ => []) c u v = .eq :=
  List.compareLex_nil_nil

/-- At unequal inputs every outcome is possible, even for a lawful comparator. -/
theorem compare_possible (ne : u ≠ v) (o : Ordering) :
    ∃ arb : Arbitrary, setCompareBy (arb A) c u v = o := by
  obtain ⟨f, h⟩ := Proofs.compare_possible u v ne c o
  obtain ⟨arb, e⟩ := arbitrary_at f
  exact ⟨arb, e.symm ▸ h⟩

theorem compare_self [Std.ReflCmp c] (f : FunctionAt A) : setCompareBy f c u u = .eq :=
  Std.ReflCmp.compare_self (cmp := List.compareLex c)

/-- Equality detection requires injectivity of the selected list function.
It needs no sorting laws on the comparator beyond recognition of equality. -/
theorem compare_eq [Std.LawfulEqCmp c] (f : FunctionAt A) :
    setCompareBy f c u v = .eq ↔ f (strict c) u = f (strict c) v :=
  Std.LawfulEqCmp.compare_eq_iff_eq (cmp := List.compareLex c)

theorem finite_compare_eq [Std.LawfulEqCmp c] (hu : (Sets.elements u).Finite) (hv : (Sets.elements v).Finite) :
    setCompareBy (finite A) c u v = .eq ↔ u = v := by
  rw [compare_eq]
  refine ⟨fun eq => (Sets.equal_iff _ _).mpr (Set.ext fun x => ?_), congrArg _⟩
  rw [← ((enumerates_iff (strict c) u).mpr hu).2, ← ((enumerates_iff (strict c) v).mpr hv).2, eq]

/-- Every candidate of the native Isabelle operation yields this comparison.
Membership already implies that the corresponding set is finite. -/
theorem finite_compare_candidates [Std.TransCmp c] [Std.LawfulEqCmp c]
    {xs ys : List A.carrier}
    (hx : xs ∈ candidates (strict c) (Sets.elements u))
    (hy : ys ∈ candidates (strict c) (Sets.elements v)) :
    setCompareBy (finite A) c u v = List.compareLex c xs ys := by
  rw [setCompareBy, finite_eq _ u (candidates_nonempty.mp ⟨_, hx⟩),
    finite_eq _ v (candidates_nonempty.mp ⟨_, hy⟩), ← candidate_eq c hx, ← candidate_eq c hy]

theorem compare_trans [Std.TransCmp c] (f : FunctionAt A) : Std.TransCmp (setCompareBy f c) :=
  { eq_swap := Std.OrientedCmp.eq_swap (cmp := List.compareLex c)
    isLE_trans := Std.TransCmp.isLE_trans (cmp := List.compareLex c) }

end Silmaril.Logic.Lem.Library.Collections.Ordered
