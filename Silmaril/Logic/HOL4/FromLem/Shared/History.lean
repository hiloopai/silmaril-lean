module

public import Silmaril.Logic.HOL4.FromLem.Shared.Translation
import Silmaril.Proofs.Logic.HOL4.FromLem.Shared.History

/-! # Agreement from defining equations and the used primitive instances -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem
open Lem.ToHOL.Shared (Site Goal goalSite)
open Development (linked InstallPolicy Contract)
open Development.Target (hol)
open Lem.Standard.VerifiedTargets (Imports restore restore_free)
open CategoryTheory (Discrete)

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (L : Scope b B S)
  (M : Core.Interpretation b.world.frag) (N : Model S)

theorem Aligned.inputs (ok : Aligned L M N) : Inputs L M N :=
  fun i _ hr σ => (ok i _ hr σ).elim fun _ e => e

/-- No ordinary value is an input hypothesis. The right side checks
equations in N and primitive *occurrences*, including those in goals. -/
theorem aligned_iff (std : @Standard _ M.types B N.families) (hs : hol.Solves b.files.extension M) :
    Aligned L M N ↔ Discrete.mk N ∈ (room S).modelsOf (presentation L).axioms ∧ Inputs L M N :=
  ⟨fun h => ⟨models L M N std h hs, Aligned.inputs L M N h⟩,
    fun h => Proofs.aligned L M N std hs h.1 h.2⟩

structure Fits : Prop where
  standard : @Standard _ M.types B N.families
  inputs : Inputs L M N
  equations : Discrete.mk N ∈ (room S).modelsOf (presentation L).axioms

/-- The target-side checks can use I directly, without first interpreting
any ordinary definition. Permission of I is a separate source obligation. -/
theorem fits_restore_iff (I : Core.Interpretation (Imports b.files.extension)) :
    Fits L (restore b.files.extension I) N ↔ @Standard _ I.types B N.families ∧
      Implements L N I ∧ Discrete.mk N ∈ (room S).modelsOf (presentation L).axioms := by
  have eq : Inputs L (restore b.files.extension I) N = Implements L N I :=
    congrArg (Implements L N) (restore_free _ I).2
  exact ⟨fun h => ⟨h.standard, eq.mp h.inputs, h.equations⟩, fun h => ⟨h.1, eq.mpr h.2.1, h.2.2⟩⟩

variable {P : InstallPolicy} {C : Contract w.frag} (X : (linked b P C).Model)

theorem aligned (fit : Fits L X.val N) : Aligned L X.val N :=
  (aligned_iff L X.val N fit.standard ((hol.admitted_iff P _ C _).mp X.property).1).mpr
    ⟨fit.equations, fit.inputs⟩

/-- One model, all rows, all native instances, all local environments. -/
theorem agreement (fit : Fits L X.val N) (i : Site b) (σ : Fin i.val.1 → Ty O 0) :
    (room S).Sat (.mk N) (sentence L i σ) ↔ i.val.2.At X.val (params N.families σ) :=
  sat_iff L X.val N fit.standard i σ (fun r h => aligned L N X fit i r h σ)

theorem preserves_goal (fit : Fits L X.val N) (q : Goal b) (h : q.val.sentence.holds X.val)
    (σ : Fin q.val.sentence.params → Ty O 0) :
    (room S).Sat (.mk N) (sentence L (goalSite b q) σ) :=
  (agreement L N X fit (goalSite b q) σ).mpr (h _)

/-- One substitution suffices for the converse on a ground claim,
even when its dependencies and other rows are polymorphic. -/
theorem ground_iff (fit : Fits L X.val N) (q : Goal b) (mono : q.val.sentence.params = 0)
    (σ : Fin q.val.sentence.params → Ty O 0) :
    (room S).Sat (.mk N) (sentence L (goalSite b q) σ) ↔ q.val.sentence.holds X.val := by
  have : Subsingleton (Core.TyEnv q.val.sentence.params) := mono.symm ▸ inferInstanceAs (Subsingleton (Core.TyEnv 0))
  exact ⟨fun h δ => Subsingleton.elim (params N.families σ) δ ▸ (agreement L N X fit (goalSite b q) σ).mp h,
    fun h => preserves_goal L N X fit q h σ⟩

/-- This works for arbitrary permitted inputs, even when the policies
for later installations depend on earlier ordinary definitions. -/
theorem expand {H : Families O} (std : @Standard _ X.val.types B H)
    (inj : Function.Injective (fun k => (L k).key)) :
    ∃ N : Model S, N.families = H ∧ Fits L X.val N ∧ Represents L X.val N := by
  obtain ⟨N, rfl, all⟩ := realize L X.val std inj
  have ok : Aligned L X.val N := fun i r hr _ => ⟨covers i r hr, all _ _⟩
  exact ⟨N, rfl, ⟨std, Aligned.inputs L _ N ok, models L _ N std ok ((hol.admitted_iff P _ C _).mp X.property).1⟩, all⟩

theorem expand_at (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key))
    {n} (V : Parameters B n) (δ : Core.TyEnv n) :
    ∃ N : Model S, Fits L X.val N ∧ Represents L X.val N ∧ params N.families V.args = δ := by
  obtain ⟨H, std, h⟩ := (Family.Vocabulary.mk O B sep V).realizes (T := X.val.types) δ
  obtain ⟨N, rfl, fit, all⟩ := expand L X std inj
  exact ⟨N, fit, all, h⟩

end Silmaril.Logic.HOL4.FromLem.Shared
