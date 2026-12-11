module

public import Silmaril.Logic.Lem.ToHOL.Shared.Schema

public section
namespace Silmaril.Logic.Lem.ToHOL.Shared.Proofs
open Core Standard.VerifiedTargets
open Development (linked Contract InstallPolicy)
open Development.Target (permitted permitted_iff)

section
variable {u v : Elaboration.World}

private theorem factors {F} (e : Elaboration.Extension u v) (f : Core.Hom F u.frag) :
    ∃ g : Core.Hom F (inputs e F primitivesOnly), g.comp (keep e f primitivesOnly) = f.comp e.hom := by
  induction e generalizing F with
  | id | replace | note | add => exact ⟨.id _, rfl⟩
  | install => exact ⟨.left, rfl⟩
  | comp a b ih jh =>
    obtain ⟨i, hi⟩ := ih f
    obtain ⟨j, hj⟩ := jh (keep a f primitivesOnly)
    exact ⟨i.comp j, (congrArg i.comp hj).trans (congrArg (fun g => g.comp b.hom) hi)⟩

theorem restore_initial (e : Elaboration.Extension u v) (M : Interpretation v.frag) :
    (restore e (M.reduct (includeImports e))).reduct e.hom = M.reduct e.hom := by
  obtain ⟨i, hi⟩ := factors e (.id _)
  change i.comp (includeImports e) = e.hom at hi
  rw [← hi]
  exact congrArg (Interpretation.reduct i) (restore_free e (M.reduct (includeImports e))).2
end

variable {t reg w fs} (b : Elaboration.Build t reg w fs) (P : InstallPolicy) (C : Contract w.frag)

theorem inputs_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ∀ I, permitted P b.files.extension C I →
        (∀ p ∈ ps, p.val.sentence.holds (restore b.files.extension I)) →
        q.val.sentence.holds (restore b.files.extension I) := by
  constructor
  · intro h I ok hp
    apply h ⟨_, (permitted_iff P _ C I).mp ok⟩
    rintro _ ⟨i, hi, rfl⟩
    exact hp i hi
  · intro h M hp
    have e := restore_reduct b.files.extension M.property
    have ok := (permitted_iff P _ C _).mpr (e.symm ▸ M.property)
    specialize h _ ok
    rw [e] at h
    exact h (fun i hi => hp _ ⟨i, hi, rfl⟩)

open Schema (width goal assertion)
variable {b} {xs : List (Entry b.world.frag)} (inc : entries b ⊆ xs)
  [DecidableEq (Ref b.world.frag (width xs))]

universe u v
open Silmaril.Inst (Comorphism)
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}

theorem post_entails_iff (ps : Set (Goal b)) (q : Goal b)
    (f : Comorphism Lem.ToHOL.institution B) (hf : f.ModelExpansive) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ((Development.Target.plain (Lem.ToHOL.lower.comp f)).room (linked b P C)).Entails
        ((fun p => f.sen b.world.frag (assertion xs (goal inc p))) '' ps)
        (f.sen b.world.frag (assertion xs (goal inc q))) := by
  let c := Lem.ToHOL.lower.comp f
  let R := (Development.Target.plain c).room (linked b P C)
  have h (N : R.Mod) (i : Goal b) :
      R.Sat N (f.sen b.world.frag (assertion xs (goal inc i))) ↔ R.Sat N (c.sen b.world.frag i.val.sentence) :=
    ((f.ρ.app b.world.frag).sat N.val _).trans
      ((Schema.holds_iff (f.mod b.world.frag N.val) xs (goal inc i)).trans
        ((f.ρ.app b.world.frag).sat N.val _).symm)
  have cover := Development.Target.expansive c (Comorphism.ModelExpansive.comp Lem.ToHOL.lower_modelExpansive hf)
  have e := ((Development.Target.lower c).ρ.app (linked b P C)).entails_map_iff
    (cover _) ((fun i : Goal b => i.val.sentence) '' ps) q.val.sentence
  refine e.trans ?_
  erw [Set.image_image]
  change R.Entails ((fun i : Goal b => c.sen b.world.frag i.val.sentence) '' ps)
    (c.sen b.world.frag q.val.sentence) ↔
    R.Entails ((fun p => f.sen b.world.frag (assertion xs (goal inc p))) '' ps)
      (f.sen b.world.frag (assertion xs (goal inc q)))
  exact forall_congr' fun N => imp_congr
    (Set.forall_mem_image.trans ((forall₂_congr (fun i _ => (h N i).symm)).trans Set.forall_mem_image.symm))
    (h N q).symm

end Silmaril.Logic.Lem.ToHOL.Shared.Proofs
