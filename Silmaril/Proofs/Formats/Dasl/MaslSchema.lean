module

public import Silmaril.Proofs.Formats.Dasl.MaslSchema.Tile

/-! Proofs of `Silmaril.Formats.Dasl.MaslSchema.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Dasl.MaslSchema

open Silmaril.Formats.JsonSchema Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.MaslSchema (inst dialect ManifestValid)

theorem validate_of_bundle {v : Masl.Value} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true)
    (valid : Valid dialect MaslBundle.bundle (inst v))
    (targets : MaslBundle.targetsResolve (inst v) = true) :
    Masl.validate v = true ∧ Masl.classify v = some .bundle := by
  obtain ⟨ms, hj, core, -⟩ := valid_bundle_iff.mp valid
  exact validate_of_core wf hver hj core targets

theorem bundle_of_validate {v : Masl.Value} (h : Masl.validate v = true)
    (hb : Masl.classify v = some .bundle) (manifest : ManifestValid (inst v)) :
    Valid dialect MaslBundle.bundle (inst v) ∧ MaslBundle.targetsResolve (inst v) = true := by
  obtain ⟨ms, hj, core, targets⟩ := core_of_validate h hb
  exact ⟨valid_bundle_iff.mpr ⟨ms, hj, core, manifest⟩, targets⟩

theorem manifest_of_bundle {v : Masl.Value} (valid : Valid dialect MaslBundle.bundle (inst v)) :
    ManifestValid (inst v) := by
  obtain ⟨-, -, -, manifest⟩ := valid_bundle_iff.mp valid
  exact manifest

theorem bundle_authoring_iff {v : Masl.Value} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true) :
    (Valid dialect MaslBundle.bundle (inst v) ∧ MaslBundle.authoringChecks (inst v) = true) ↔
      (Masl.validate v = true ∧ Masl.classify v = some .bundle ∧ ManifestValid (inst v) ∧
        MaslBundle.imagesResolve (inst v) = true) := by
  simp only [MaslBundle.authoringChecks, Bool.and_eq_true]
  constructor
  · rintro ⟨valid, targets, images⟩
    obtain ⟨h, hb⟩ := validate_of_bundle wf hver valid targets
    exact ⟨h, hb, manifest_of_bundle valid, images⟩
  · rintro ⟨h, hb, manifest, images⟩
    obtain ⟨valid, targets⟩ := bundle_of_validate h hb manifest
    exact ⟨valid, targets, images⟩

theorem validate_of_authoring {v : Masl.Value} {fuel : Nat} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true)
    (h : MaslBundle.authoring MaslBundle.bundle fuel (inst v) = some true) :
    Masl.validate v = true ∧ Masl.classify v = some .bundle := by
  simp only [MaslBundle.authoring, Option.map_eq_some_iff, Bool.and_eq_true] at h
  obtain ⟨b, hb, hb', hchecks⟩ := h
  subst hb'
  simp only [MaslBundle.authoringChecks, Bool.and_eq_true] at hchecks
  exact validate_of_bundle wf hver ⟨fuel, hb⟩ hchecks.1

theorem hasKey_of_member {es : List (String × Masl.Value)} {k : String} {x : Masl.Value}
    (h : Masl.member es k = some x) : Inst.hasKey (es.map conv) k = true := by
  rw [hasKey_conv]
  exact List.any_eq_true.mpr ⟨_, member_mem h, by simp⟩

theorem tile_authoring_iff {v : Masl.Value} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true) :
    (Valid dialect MaslBundle.tile (inst v) ∧ MaslBundle.authoringChecks (inst v) = true) ↔
      (Masl.tileManifest v = true ∧ ManifestValid (inst v) ∧
        MaslBundle.imagesResolve (inst v) = true) := by
  constructor
  · rintro ⟨valid, checks⟩
    obtain ⟨vb, ms, hj, hname, hslash⟩ := valid_tile_iff.mp valid
    obtain ⟨h, hb, manifest, images⟩ := (bundle_authoring_iff wf hver).mp ⟨vb, checks⟩
    refine ⟨tileManifest_iff.mpr ⟨h, ?_⟩, manifest, images⟩
    obtain ⟨es, r, ho, hr⟩ := classify_bundle hb
    obtain ⟨hd, hwf⟩ := wellFormed_entries wf ho
    have hms : ms = es.map conv := by
      rw [objectEntries_some ho] at hj; exact (Inst.object.inj hj).symm
    subst hms
    obtain ⟨ms', hms', core, -⟩ := valid_bundle_iff.mp vb
    cases (Inst.object.inj (hms'.symm.trans (objectEntries_some ho)))
    obtain ⟨-, -, -, -, hres, -⟩ := core
    have hrl : Inst.lookup (es.map conv) "resources" = some (inst r) := by
      rw [lookup_member hd, hr]; rfl
    obtain ⟨rs, hrs, -⟩ := (resources_iff (hwf _ (member_mem hr))).mpr (hres _ hrl)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
      (show (Inst.lookup (es.map conv) "name").isSome = true by
        rw [lookup_member hd]
        rw [hasKey_conv] at hname
        obtain ⟨p, hp, hpk⟩ := List.any_eq_true.mp hname
        have := lookup_of_mem hd hp
        rw [lookup_member hd, show p.1 = "name" by simpa using hpk] at this
        rw [this]; rfl)
    obtain ⟨x, hx, rfl⟩ := (member_some_iff hd).mp hy
    obtain ⟨esr, hor, hroot⟩ := hasRootResource_iff hrs
    refine ⟨es, r, rs, ho, ⟨x, hx, string?_isSome.mpr (manifest_name (hj ▸ manifest) hy)⟩,
      hr, hrs, ?_⟩
    rw [hroot]
    exact hslash _ hrl _ (objectEntries_some hor)
  · rintro ⟨htile, manifest, images⟩
    obtain ⟨h, es, r, rs, ho, ⟨x, hx, -⟩, hr, hrs, hroot⟩ := tileManifest_iff.mp htile
    have hb := classify_of ho hr
    obtain ⟨hd, -⟩ := wellFormed_entries wf ho
    obtain ⟨vb, checks⟩ := (bundle_authoring_iff wf hver).mpr ⟨h, hb, manifest, images⟩
    refine ⟨valid_tile_iff.mpr ⟨vb, es.map conv, objectEntries_some ho, hasKey_of_member hx,
      fun y hy rs' hrs' => ?_⟩, checks⟩
    rw [lookup_member hd, hr] at hy
    cases hy
    obtain ⟨esr, hor, hroot'⟩ := hasRootResource_iff hrs
    rw [objectEntries_some hor] at hrs'
    cases hrs'
    rw [← hroot', hroot]

end Silmaril.Proofs.Formats.Dasl.MaslSchema
