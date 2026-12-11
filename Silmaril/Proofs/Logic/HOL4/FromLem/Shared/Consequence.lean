module

public import Silmaril.Logic.HOL4.FromLem.Shared.Rooms
import Mathlib.Logic.Equiv.Fin.Basic

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared.Proofs
open Lem CategoryTheory
open Lem.ToHOL.Shared (Site Goal entries goalSite)
open Lem.ToHOL.Shared.Schema (width bound)
open Development (linked InstallPolicy Contract)

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (P : InstallPolicy) (C : Contract w.frag)
  (L : Scope b B S) (V : Parameters B (width (entries b)))
  (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key))

theorem claims (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      (rows b P C).Entails (goalSite b '' ps) (goalSite b q) := by
  constructor
  · intro h M hp
    apply (ToHOL.Shared.goal_iff b M.val q).mpr
    apply h M
    rintro _ ⟨i, hi, rfl⟩
    exact (ToHOL.Shared.goal_iff b M.val i).mp (hp _ ⟨i, hi, rfl⟩)
  · intro h M hp
    apply (ToHOL.Shared.goal_iff b M.val q).mp
    apply h M
    rintro _ ⟨i, hi, rfl⟩
    exact (ToHOL.Shared.goal_iff b M.val i).mpr (hp _ ⟨i, hi, rfl⟩)

include sep inj

theorem reflect (ps : Set (Goal b)) (q : Goal b)
    (h : (room S).Entails ((presentation L).axioms ∪ instances L (goalSite b '' ps)) (conclusion L V q)) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence := by
  intro X hx
  obtain ⟨A, eq⟩ := expansive P C L V sep inj X
  change Joint.read A = X at eq
  subst X
  apply (ToHOL.Shared.goal_iff _ _ q).mp
  apply (Joint.holds_iff A (goalSite b q)).mp
  intro δ
  apply h (.mk (A.native δ))
  rintro p (law | ⟨_, ⟨i, hi, rfl⟩, σ, rfl⟩)
  · exact (A.fits δ).equations p law
  · exact preserves_goal L _ (Joint.read A) (A.fits δ) i (hx _ ⟨i, hi, rfl⟩) σ

variable {P C} (X : (linked b P C).Model) (W : Parameters B (capacity b))

include W in
/-- Give every entry its own fresh vector. A failing row needs just
one counterexample vector, even if others have different arities. -/
theorem simultaneous :
    ∃ N, Fits L X.val N ∧ Represents L X.val N ∧ ∀ i : Site b,
      ((∀ σ, (room S).Sat (.mk N) (sentence L i σ)) ↔ Lem.ToHOL.family.holds X.val i.val.2.source) := by
  classical
  let xs := entries b
  let site (k : Fin xs.length) : Site b := ⟨xs.get k, List.get_mem _ _⟩
  have picks (i : Site b) : ∃ δ, (ToHOL.Shared.Schema.row xs i).At X.val δ →
      Lem.ToHOL.family.holds X.val i.val.2.source := by
    by_cases h : Lem.ToHOL.family.holds X.val i.val.2.source
    · exact ⟨fun _ => ⟨Bool, false⟩, fun _ => h⟩
    · obtain ⟨δ, fail⟩ := not_forall.mp (mt (ToHOL.Shared.Schema.all_iff X.val xs i).mp h)
      exact ⟨δ, fun e => (fail e).elim⟩
  choose d hd using picks
  let pair := @finProdFinEquiv xs.length (width xs)
  let vector : Core.TyEnv (capacity b) := fun j => d (site (pair.symm j).1) (pair.symm j).2
  obtain ⟨N, fit, reps, all⟩ := expand_at L X sep inj W vector
  refine ⟨N, fit, reps, fun i => ⟨?_, preserves L _ N fit.standard (aligned L N X fit) i⟩⟩
  intro h
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp i.property
  have eq : site k = i := Subtype.ext hk
  let σ := fun j => W.args (pair (k, Fin.castLE (bound xs i) j))
  have atType : params N.families σ = d i ∘ Fin.castLE (bound xs i) := by
    funext j
    apply (congrFun all (pair (k, Fin.castLE (bound xs i) j))).trans
    simp only [vector, Equiv.symm_apply_apply, eq, Function.comp_apply]
  apply hd i
  apply (ToHOL.Shared.Schema.at_iff _ _ _ _).mpr
  rw [← atType]
  exact (agreement L _ X fit i σ).mp (h σ)

end Silmaril.Logic.HOL4.FromLem.Shared.Proofs
