module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Admission

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
open Core Elaboration Development CrossTarget.Scheduled
open Development.Target VerifiedTargets
open Reconstruction.Whole (Alignment Profile Ready ChainReady)

variable {w u v z : World} {P : InstallPolicy} {S : Reconstruction.Whole.Contract}
  {f : Extension w v} {s d p} (i : Reconstruction.Whole.Installation S f s d p) (R : Meaning S)

public theorem input_iff :
    inputLaw P R i ↔ ∀ C N, N ∈ (follow P f C).admitted → R i N := by
  constructor
  · intro law C N hn
    let I := N.reduct (includeImports f)
    have eq : restore f I = N := restore_reduct f hn
    have h := (permitted_iff P f C I).mpr (eq.symm ▸ hn)
    exact eq ▸ law I h.2
  · intro all I h
    let C : Development.Contract w.frag := ⟨Set.univ, ∅⟩
    exact all C _ ((permitted_iff P f C I).mp ⟨⟨Set.mem_univ _, fun _ he => he.elim⟩, h⟩)

public theorem site_inputs {e : Extension w z} {a : Site z} {pre : Extension w a.before}
    (cut : Cut e pre a.through) (C : Development.Contract w.frag) (I : Interpretation (Imports a.install.extension)) :
    (∃ N ∈ (follow P e C).admitted, (N.reduct a.suffix.hom).reduct (includeImports a.install.extension) = I) ↔
      permitted P a.install.extension (follow P pre C) I ∧ restore a.install.extension I ∈ canExtend P a.suffix Set.univ := by
  rw [cut.contract]
  let f := a.install.extension
  let B := follow P f (follow P pre C)
  have image := canExtend_image P a.suffix B Set.univ
  rw [Set.inter_univ] at image
  constructor
  · rintro ⟨N, h, rfl⟩
    have both := (Set.ext_iff.mp image _).mp ⟨N, h, rfl⟩
    rw [permitted_iff, restore_reduct f both.1]
    exact both
  · rintro ⟨hp, live⟩
    obtain ⟨N, h, eq⟩ := (Set.ext_iff.mp image _).mpr ⟨(permitted_iff P f _ I).mp hp, live⟩
    exact ⟨N, h, by rw [eq, (restore_free f I).2]⟩

variable {φ : Reconstruction.Whole.Profile} (A : Alignment φ) {js : List Job}

private theorem code (b : Code w js v) (tail : Extension v z) (h : Ready A (Reconstruction.eraseCode b))
    (a : Site z) (ha : a ∈ codeSites tail b) :
    ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub, A.install x := by
  induction b with
  | done => cases ha
  | defn _ _ _ _ rest ih | claim _ rest ih => exact ih tail (fun j => h j.succ) ha
  | install i ok rest ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h 0
    · exact ih tail (fun j => h j.succ) ha

public theorem sites {t reg out fs} (b : Files t reg w fs out z) (h : ChainReady A (Reconstruction.eraseFiles b))
    (a : Site z) (ha : a ∈ CrossTarget.Scheduled.sites b) :
    ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub, A.install x := by
  induction b with
  | nil => cases ha
  | cons file tail ih =>
    rcases List.mem_append.mp ha with ha | ha
    · exact code A file.code tail.extension h.1 a ha
    · exact ih h.2 a ha

public theorem site_iff {e : Extension w z} {a : Site z} {pre : Extension w a.before}
    (cut : Cut e pre a.through) (C : Development.Contract w.frag)
    (x : Reconstruction.Whole.Installation S a.install.extension a.scope a.decl a.pub) :
    (∀ N ∈ (follow P e C).admitted, R x (N.reduct a.suffix.hom)) ↔
    ∀ I, permitted P a.install.extension (follow P pre C) I →
      restore a.install.extension I ∈ canExtend P a.suffix Set.univ → R x (restore a.install.extension I) := by
  let g := a.install.extension
  have reconstruct (N : Interpretation z.frag) (h : N ∈ (follow P e C).admitted) :
      restore g ((N.reduct a.suffix.hom).reduct (includeImports g)) = N.reduct a.suffix.hom := by
    rw [cut.contract] at h
    exact restore_reduct g (Denotation.Proofs.reduce P a.suffix (follow P g (follow P pre C)) h)
  constructor
  · intro all I allowed live
    obtain ⟨N, h, eq⟩ := (site_inputs cut C I).mpr ⟨allowed, live⟩
    rw [← eq, reconstruct N h]
    exact all N h
  · intro localLaw N h
    obtain ⟨allowed, live⟩ := (site_inputs cut C _).mp ⟨N, h, rfl⟩
    rw [← reconstruct N h]
    exact localLaw _ allowed live

public theorem aligned {t reg fs} (b : Build t reg w fs) (R : Meaning φ.install)
    (h : ChainReady A (Reconstruction.eraseFiles b.files))
    (checks : ∀ {u v} {f : Extension u v} {s d p} (i : Reconstruction.Whole.Installation φ.install f s d p),
      A.install i → inputLaw P R i) (a : Site b.world) (job : a ∈ CrossTarget.Scheduled.sites b.files) :
    ∃ x : Reconstruction.Whole.Installation φ.install a.install.extension a.scope a.decl a.pub,
      A.install x ∧ ∀ C (N : (linked b P C).Model), R x (N.val.reduct a.suffix.hom) := by
  obtain ⟨x, ok⟩ := sites A b.files h a job
  obtain ⟨_, cut⟩ := site_cut b job
  refine ⟨x, ok, fun C N => ?_⟩
  exact (site_iff R cut C x).mpr (fun I allow _ => checks x ok I allow.2) N.val N.property

end Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
