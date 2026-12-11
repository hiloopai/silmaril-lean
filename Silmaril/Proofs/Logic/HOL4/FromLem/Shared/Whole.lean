module

public import Silmaril.Logic.HOL4.FromLem.Shared.Source
public import Silmaril.Logic.Lem.ToHOL.Shared.Whole

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared.Proofs
open Lem
open Lem.Reconstruction.Whole (Profile Alignment ReaderAt Certificate)
open Lem.ToHOL.Shared (entries goalSite)
open Lem.ToHOL.Shared.Schema (width)
open Lem.ToHOL.Shared.Whole (Reading job)
open Lem.Development (linked InstallPolicy Contract)

variable {t reg w fs} {b : Elaboration.Build t reg w fs}
  {φ : Profile} {A : Alignment φ} {r D} {R : ReaderAt A r D} (u : Certificate R b)
  {O : TypeOps} {B : Library O} {S : Signature O} (L : Scope b B S)
  {P : InstallPolicy} {C : Contract w.frag} (V : Parameters B (width (entries b)))
  (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key))

include sep inj in
theorem countermodel (X : (linked b P C).Model) (ps : Set (Reading u)) (q : Reading u)
    (μ : (x : Reading u) → x.val.Meaning X.val.types)
    (law : ∀ x ∈ insert q ps, x.val.Realized (X.val.reduct x.val.claim.extension.hom) (μ x))
    (yes : ∀ x ∈ ps, x.val.Holds (X.val.reduct x.val.claim.extension.hom) (μ x))
    (no : ¬q.val.Holds (X.val.reduct q.val.claim.extension.hom) (μ q)) :
    ∃ N, Fits L X.val N ∧
      .mk N ∈ (room S).modelsOf ((presentation L).axioms ∪ instances L (goalSite b '' (job u '' ps))) ∧
      ¬(room S).Sat (.mk N) (conclusion L V (job u q)) := by
  obtain ⟨J, eq⟩ := expansive P C L V sep inj X
  change Joint.read J = X at eq
  subst X
  have bad := mt (original_iff u.tree u.matches J q (μ q) (law q (.inl rfl))).mp no
  obtain ⟨δ, fail⟩ := not_forall.mp bad
  refine ⟨J.native δ, J.fits δ, ?_, fail⟩
  rintro _ (he | ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, σ, rfl⟩)
  · exact (J.fits δ).equations _ he
  · exact original_instance u.tree u.matches x J.read _ (J.fits δ) (μ x) (law x (.inr hx)) (yes x hx) σ

end Silmaril.Logic.HOL4.FromLem.Shared.Proofs
