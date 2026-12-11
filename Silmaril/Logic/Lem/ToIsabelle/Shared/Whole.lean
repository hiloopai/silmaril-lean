module

public import Silmaril.Logic.Lem.ToHOL.Shared.Whole
public import Silmaril.Logic.Lem.ToIsabelle.Shared.Schema

/-! # The same lexical Lem interpretations in the two shared target rooms -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared.Whole
open Core
open Reconstruction.Whole (Certificate Profile Alignment ReaderAt)
open Lem.ToHOL.Shared (Entry entries)
open Lem.ToHOL.Shared.Whole (Reading job)
open Lem.ToHOL.Shared.Schema (goal width)
open Development (linked InstallPolicy Contract)
open Development.Target (permitted)
open Standard.VerifiedTargets (Imports restore)

variable {t reg w fs} {b : Elaboration.Build t reg w fs}
  {φ : Profile} {A : Alignment φ} {r D} {R : ReaderAt A r D} (u : Certificate R b)
  {xs : List (Entry b.world.frag)} (inc : entries b ⊆ xs) [DecidableEq (Ref b.world.frag (width xs))]

/-- Use the Pure expansion of the shared HOL model at each assignment.
The lexical realization suffices even before checking input permission. -/
theorem project_iff (I : Interpretation (Imports b.files.extension)) (x : Reading u)
    (μ : x.val.Meaning I.types)
    (law : x.val.Realized ((restore b.files.extension I).reduct x.val.claim.extension.hom) μ) :
    (∀ δ, (Schema.room xs).Sat (Schema.project I δ) (Schema.judgment xs (goal inc (job u x)))) ↔
      x.val.Holds ((restore b.files.extension I).reduct x.val.claim.extension.hom) μ :=
  (Schema.goal_iff inc I (job u x)).trans (x.val.holds_iff (restore b.files.extension I) μ law)

/-- The premises and conclusion keep their original scope, type context
and universal closure. All use one reconstruction of each permitted input. -/
theorem rooms_iff (P : InstallPolicy) (C : Contract w.frag)
    (μ : ∀ I : Interpretation (Imports b.files.extension), permitted P b.files.extension C I →
      (x : Reading u) → x.val.Meaning I.types)
    (ps : Set (Reading u)) (q : Reading u)
    (law : ∀ I ok, ∀ x ∈ insert q ps,
      x.val.Realized ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) :
    let source := ∀ I ok,
      (∀ x ∈ ps, x.val.Holds ((restore b.files.extension I).reduct x.val.claim.extension.hom) (μ I ok x)) →
        q.val.Holds ((restore b.files.extension I).reduct q.val.claim.extension.hom) (μ I ok q)
    let S := linked b P C
    let hol := fun p => Lem.ToHOL.Shared.Schema.assertion xs (goal inc p)
    let isa := fun p => Schema.assertion xs (goal inc p)
    ((Development.hol.I.obj S).Entails (hol '' (job u '' ps)) (hol (job u q)) ↔ source) ∧
      ((Development.isabelle.I.obj S).Entails (isa '' (job u '' ps)) (isa (job u q)) ↔ source) :=
  let e := Lem.ToHOL.Shared.Whole.inputs_iff u P C μ ps q law
  ⟨(Lem.ToHOL.Shared.Schema.room_entails_iff P C inc _ _).symm.trans e,
    (Schema.room_entails_iff inc P C _ _).symm.trans e⟩

end Silmaril.Logic.Lem.ToIsabelle.Shared.Whole
