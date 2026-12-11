module

import OriginalMaybe
import Silmaril.Logic.Lem.Shallow.MaybeClaims
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Kernel replay of all claims in the pinned Maybe file

`tests/lem/structural.py --kernel-maybe` builds OriginalMaybe from
the pin in a temporary directory. Use the actual allocated family and
recover both the Boolean observations and the polymorphic propositions.
-/

namespace Silmaril.Logic.Lem.Tests.MaybeAssertions

open Core Library.Structural
open scoped Shallow
open Shallow.MaybeClaims (cases just nothing opt equiv neg cases_just cases_nothing)
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

noncomputable section

private abbrev bit : HOL.Pointed := ⟨Bool, false⟩

variable {old : List TypeCtor} {D : TypeModel} {G : Datatype.Group (Maybe.header old)}
  (e : G = Maybe.group old) (h : G.Realizes D)

/-- The Boolean dictionary uses `equiv`. The option dictionary uses
the structural comparator. Mapping negation and binding its injection
give the same three observations. The last bind ignores its input. -/
private def results : List Bool :=
  let n := nothing e h bit
  let j := just e h bit
  let eq := Shallow.Manual.cmp (opt D bit)
  let mb := cases (B := Bool) e h bit
  let yes := mb false (fun _ => true)
  let no := mb true (fun _ => false)
  let mapped := cases e h bit n (fun x => j (neg x))
  let three := [eq (mapped n) n, eq (mapped (j true)) (j false), eq (mapped (j false)) (j true)]
  [eq n n, neg (eq (j true) n), neg (eq (j false) (j true)), eq (j false) (j false),
   equiv (mb true neg n) true, equiv (mb false neg n) false,
   equiv (mb true neg (j true)) false, equiv (mb true neg (j false)) true,
   yes (j true), neg (yes n), neg (no (j true)), no n,
   equiv (mb true id n) true, equiv (mb false id n) false,
   equiv (mb true id (j true)) true, equiv (mb true id (j false)) false] ++
    three ++ three ++ [eq (cases e h bit n (fun _ => n) (j false)) n]

private theorem disjoint (x : Bool) : just e h bit x ≠ nothing e h bit := by
  intro eq
  have bad := congrArg (cases e h bit false (fun _ => true)) eq
  rw [cases_nothing, cases_just] at bad
  cases bad

private theorem injective : Function.Injective (just e h bit) := by
  intro x y eq
  simpa only [cases_just, id_eq] using congrArg (cases e h bit false id) eq

private theorem cmp_self (A : HOL.Pointed) (x : A.carrier) : Shallow.Manual.cmp A x x = true :=
  (Shallow.Manual.cmp_iff ..).2 rfl

private theorem cmp_diff {A : HOL.Pointed} {x y : A.carrier} (d : x ≠ y) : Shallow.Manual.cmp A x y = false :=
  Bool.eq_false_iff.mpr fun k => d ((Shallow.Manual.cmp_iff ..).1 k)

private theorem neg_eq (b : Bool) : neg b = !b := by cases b <;> lem_rfl
private theorem equiv_self (b : Bool) : equiv b b = true := by cases b <;> lem_rfl

private theorem truth : results e h = List.replicate 23 true := by
  have f := cmp_diff (A := opt D bit) (disjoint e h true)
  have g := cmp_diff (A := opt D bit) ((injective e h).ne Bool.false_ne_true)
  simp only [results, cases_nothing, cases_just, id_eq, f, g, neg_eq, Bool.not_false,
    Bool.not_true, cmp_self, equiv_self]
  rfl

open OriginalMaybe (parsed names)

private def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private def prep := Shallow.success (Standard.prepare t parsed.val (some Standard.fullPredicates))
  (by rcases on with rfl | rfl <;> lem_rfl)

-- The allocation also contains Basic_classes.ordering. Check the full
-- schema at the original index instead of requiring a singleton table.
private def family :=
  (prep t on).val.groups.families[0]'(by rcases on with rfl | rfl <;> decide +kernel)
private def prior := (family t on).schema.header.old
private theorem head_eq : (family t on).schema.header = Maybe.header (prior t on) := by
  rcases on with rfl | rfl <;> lem_rfl
private def allocated : Datatype.Group (Maybe.header (prior t on)) :=
  head_eq t on ▸ (family t on).schema.group
private theorem profile : allocated t on = Maybe.group (prior t on) :=
  Source.shape_injective (by rcases on with rfl | rfl <;> lem_rfl)

attribute [local irreducible] prep

private theorem realized : (allocated t on).Realizes (prep t on).val.types :=
  (Source.reheader (head_eq t on)).mpr
    ((prep t on).val.groups.realizes (family t on) (by unfold family; exact List.getElem_mem ..))

private theorem start :
    let p := (prep t on).val
    (Elaboration.linkFilesWith p.rules p.types p.hooks parsed.val).toOption.isSome := by
  rcases on with rfl | rfl <;> lem_rfl

private def linked := parsed.start (prep t on).val (start t on)
private theorem replay :
    Standard.linkSources t sources (some Standard.fullPredicates) = .ok (linked t on) :=
  parsed.start_standard_ok (prep t on).property (start t on)

attribute [local irreducible] linked

private theorem observations :
    (linked t on).development.claims.map (fun c => (c.key, c.run)) =
      names.zip (results (profile t on) (realized t on)) := by
  rcases on with rfl | rfl <;> lem_rfl

private def keys : List String := ["isJustNothing", "fromMaybe", "maybe_map", "maybe_bind"]

open Shallow.MaybeClaims in
private theorem statements :
    let e := profile t on
    let h := realized t on
    keys.map (fun k => Shallow.proposition? (linked t on).development ["Maybe", k]) =
      [some (tagNative e h), some (fromNative e h), some (mapNative e h), some (bindNative e h)] := by
  rcases on with rfl | rfl <;> lem_rfl

open Shallow.MaybeClaims in
private theorem lemmas :
    keys.map (fun k => Shallow.proposition? (linked t on).development ["Maybe", k]) =
      List.replicate 4 (some True) := by
  rw [statements]
  let e := profile t on
  let h := realized t on
  have a : tagNative e h := tag_holds e h
  have b : fromNative e h := from_holds e h
  have c : mapNative e h := laws_hold e h _ _
  have d : bindNative e h := laws_hold e h _ _
  rw [eq_true a, eq_true b, eq_true c, eq_true d]; rfl

include on in
theorem original :
    ∃ d, Standard.linkSources t sources (some Standard.fullPredicates) = .ok d ∧
      names.length = 23 ∧
      d.development.claims.map (fun c => (c.key, c.run)) = names.map (fun k => (k, true)) ∧
      keys.map (fun k => Shallow.proposition? d.development ["Maybe", k]) =
        List.replicate 4 (some True) := by
  refine ⟨linked t on, replay t on, rfl, ?_, lemmas t on⟩
  rw [observations, truth]
  rfl

run_elab do
  for ax in ← Lean.collectAxioms ``original do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved axiom {ax}"

end
end Silmaril.Logic.Lem.Tests.MaybeAssertions
