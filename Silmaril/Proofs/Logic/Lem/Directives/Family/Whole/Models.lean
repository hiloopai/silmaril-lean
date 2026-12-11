module

public import Silmaril.Logic.Lem.Directives.Family.Whole.Defs
public import Silmaril.Logic.Lem.Directives.Family.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning

public section
namespace Silmaril.Logic.Lem.Directives.Family.Proofs
open Core
variable {w : Elaboration.World} {t : Surface.Target}

universe U V
open Silmaril.Inst (Comorphism)
open Development Development.Target
open Standard.VerifiedTargets (Imports includeImports restore)
open CrossTarget.Scheduled (Site sites)
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  {F G : Fragment} {get : Reconstruction.Expression.Lookup F} {ns : Elaboration.Namespace} {src : Surface.DeclNode}
  (q : Checked t get ns src) (f : Hom F G) (E : EquationCompiler c)

theorem obligations_iff (X : B.Mod (c.sig G)) :
    q.Obligations f E X ↔ q.Uniform ((c.mod G X).reduct f) := by
  constructor
  · intro ok n σ δ r
    obtain ⟨cover, inj, rows⟩ := ok σ
    cases has : q.casePath with
    | none => exact ⟨⟨inj has δ, fun h => cover h δ⟩, fun p hp => by rw [has] at hp; cases hp⟩
    | some p =>
      exact (q.realizes_iff σ has f r E X (rows p has .bool).1).mpr
        ⟨(rows p has r).1, cover, (rows p has r).2⟩ δ
  · intro h n σ
    exact ⟨fun ex δ => (h σ δ .bool).1.2 ex, fun _ δ => (h σ δ .bool).1.1,
      fun p hp r => ⟨(q.hits_iff σ hp f r E X).mpr (fun δ => ((h σ δ r).2 p hp).1),
        fun δ => ((h σ δ r).2 p hp).2⟩⟩

variable {reg : Elaboration.Registry} {fs : List Surface.File} (b : Elaboration.Build t reg w fs)

theorem law_iff (X : B.Mod (c.sig b.world.frag))
    (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension))
    {a : Site b.world} (i : AtSite t a) :
    law t i ↔ (certificate i).Obligations a.through.hom E X := by
  rw [obligations_iff, (E.runtime_iff b X).mpr ⟨hs, hi⟩, runtime_reduct]
  rfl

theorem joint_iff (cover : c.ModelExpansive) :
    (∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
      ∃ i : AtSite t a, law t i) ↔
    ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      (c.mod _ X).reduct (includeImports b.files.extension) =
        (runtime b.world).reduct (includeImports b.files.extension) ∧
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
        ∃ i : AtSite t a, (certificate i).Obligations a.through.hom E X := by
  constructor
  · intro h
    obtain ⟨X, hs, hi⟩ := E.runtime_exists b cover
    refine ⟨X, hs, hi, ?_⟩
    intro a ha family
    obtain ⟨i, ok⟩ := h a ha family
    exact ⟨i, (law_iff E b X hs hi i).mp ok⟩
  · rintro ⟨X, hs, hi, h⟩ a ha family
    obtain ⟨i, ok⟩ := h a ha family
    exact ⟨i, (law_iff E b X hs hi i).mpr ok⟩

theorem inputs_iff (cover : c.ModelExpansive) (P : InstallPolicy) (C : Development.Contract w.frag)
    (I : Interpretation (Imports b.files.extension)) :
    (∃ X : B.Mod (c.sig b.world.frag), c.mod _ X ∈ (follow P b.files.extension C).admitted ∧
      (c.mod _ X).reduct (includeImports b.files.extension) = I ∧
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
        ∃ i : AtSite t a, (certificate i).Obligations a.through.hom E X) ↔
    permitted P b.files.extension C I ∧
      ∀ a ∈ sites b.files, (a.decl.val matches .directive (.patternMatch ..)) →
        ∃ i : AtSite t a, (certificate i).Uniform ((restore b.files.extension I).reduct a.through.hom) := by
  simp only [obligations_iff, permitted_iff]
  constructor
  · rintro ⟨X, adm, eq, h⟩
    rw [← eq, Standard.VerifiedTargets.restore_reduct _ adm]
    exact ⟨adm, h⟩
  · rintro ⟨adm, h⟩
    obtain ⟨X, eq⟩ := cover _ (restore b.files.extension I)
    change c.mod _ X = _ at eq
    refine ⟨X, ?_⟩
    rw [eq]
    exact ⟨adm, (Standard.VerifiedTargets.restore_free _ I).2, h⟩

theorem site_expansion_iff (cover : c.ModelExpansive) {a : Site b.world} (i : AtSite t a)
    {pre} (cut : Standard.Denotation.Cut b.files.extension pre a.through)
    (P : InstallPolicy) (C : Development.Contract w.frag) (A : Interpretation a.before.frag) :
    (∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
      permitted P b.files.extension C ((c.mod _ X).reduct (includeImports b.files.extension)) ∧
      (c.mod _ X).reduct a.through.hom = A ∧ (certificate i).Obligations a.through.hom E X) ↔
      A ∈ (reachable P a.through (follow P pre C)).admitted ∧ (certificate i).Uniform A := by
  rw [admitted_reachable, ← cut.contract]
  constructor
  · rintro ⟨X, hs, hi, rfl, ok⟩
    exact ⟨⟨_, (E.admitted_iff P _ C X).mpr ⟨hs, hi⟩, rfl⟩,
      (obligations_iff _ _ E X).mp ok⟩
  · rintro ⟨⟨M, hm, red⟩, ok⟩
    obtain ⟨X, hx⟩ := cover _ M
    change c.mod _ X = M at hx
    obtain ⟨hs, hi⟩ := (E.admitted_iff P _ C X).mp (hx.symm ▸ hm)
    refine ⟨X, hs, hi, ?_, (obligations_iff _ _ E X).mpr ?_⟩ <;> rw [hx, red]
    exact ok

theorem goals_iff (enabled : w.rules.isSome)
    (x : Reconstruction.Whole.BatchTree (profile t) t fs (Reconstruction.eraseBuild b))
    (h : x.Matches (alignment t))
    (X : B.Mod (c.sig b.world.frag)) (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension)) :
    (∀ row ∈ goals c b, (B.I.obj _).Sat X row.2) ↔
      ∀ g ∈ Reconstruction.Whole.goals b x h,
        g.Holds (runtime g.claim.origin) (fun _ => Reconstruction.Expression.noForms) := by
  rw [E.runtime_goals_at b X hs hi, ← Reconstruction.Whole.goals_eq b x h, List.forall_mem_map]
  refine forall_congr' fun g => imp_congr_right fun _ => ?_
  have active : g.claim.origin.rules.isSome := by
    rw [← g.claim.extension.rules_eq, b.files.extension.rules_eq]
    exact enabled
  exact g.origin_iff _ _ ⟨g.claim.origin.dataLaw active, g.claim.origin.listsLaw active,
    by intro _ _ _ _ op; cases op⟩

end Silmaril.Logic.Lem.Directives.Family.Proofs
