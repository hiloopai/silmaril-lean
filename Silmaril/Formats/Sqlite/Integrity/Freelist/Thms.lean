module

public import Silmaril.Formats.Sqlite.Integrity.Freelist.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

/-! # Soundness facts for parsed freelist evidence -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Freelist

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity

/-- The parsed freelist claim is exactly the landed ownership claim for the
reader result. -/
theorem Evidence.claim_eq (e : Evidence) :
    e.claim = Ownership.FreelistClaim.ofFile e.freelist := rfl

/-- `Evidence.entries` exposes exactly the trunk and leaf roles of the parsed
freelist claim. -/
theorem Evidence.entries_eq (e : Evidence) :
    e.entries = e.trunks.map (⟨·, Ownership.Role.freelistTrunk⟩) ++
      e.leaves.map (⟨·, Ownership.Role.freelistLeaf⟩) := by
  simp [Evidence.entries, Evidence.trunks, Evidence.leaves, Evidence.claim,
    Ownership.Claims.entries, Ownership.FreelistClaim.ofFile]

/-- What the landed reader proves about a parsed freelist claim: all freelist
pages are distinct, ownable, counted by the header, and every listed leaf is
connected to a parsed trunk. This is the existing `Ownership.freelist?_claim`
specialized to `Evidence`. -/
theorem Evidence.claim_spec (e : Evidence) :
    (e.trunks ++ e.leaves).Nodup ∧
    (∀ page ∈ e.trunks ++ e.leaves,
      2 ≤ page ∧ page ≤ e.image.pageCount ∧ ¬ (Ownership.Frame.ofImage e.image).Reserved page) ∧
    e.trunks.length + e.leaves.length = e.image.header.freelistCount ∧
    (∀ t ∈ e.trunks, ∃ trunk, File.parseFreelistTrunk? e.image t = some trunk ∧
      ∀ leaf ∈ trunk.leaves.toList, leaf ∈ e.leaves) ∧
    (∀ leaf ∈ e.leaves, ∃ t ∈ e.trunks, ∃ trunk,
      File.parseFreelistTrunk? e.image t = some trunk ∧ leaf ∈ trunk.leaves.toList) := by
  exact Ownership.freelist?_claim e.image e.freelist e.parsed

/-- If the complete claims built with parsed freelist evidence classify as
owned, then the ownership rule is exact for those claims. -/
theorem Evidence.exact_of_classify_owned (e : Evidence)
    (trees : List Ownership.TreeClaim) (chains : List Ownership.ChainClaim)
    (h : Ownership.classify (Ownership.Frame.ofImage e.image) (e.claimsWith trees chains) = .owned) :
    Ownership.Exact (Ownership.Frame.ofImage e.image) (e.claimsWith trees chains) :=
  (Ownership.classify_owned_iff _ _).mp h |>.2.2

/-- `checkImage = valid` is just the executable ownership classifier succeeding
after `File.freelist?` produced evidence. -/
theorem checkImage_valid_exact {image : File.Image} {trees : List Ownership.TreeClaim}
    {chains : List Ownership.ChainClaim} (h : checkImage image trees chains = .valid) :
    ∃ freelist, File.freelist? image = some freelist ∧
      Ownership.Exact (Ownership.Frame.ofImage image)
        ({ trees, chains, freelist := Ownership.FreelistClaim.ofFile freelist } : Ownership.Claims) := by
  unfold checkImage at h
  cases hfree : File.freelist? image with
  | none => simp [hfree] at h
  | some freelist =>
    refine ⟨freelist, rfl, ?_⟩
    cases hclass : Ownership.classify (Ownership.Frame.ofImage image)
        ({ trees, chains, freelist := Ownership.FreelistClaim.ofFile freelist } : Ownership.Claims) with
    | owned => exact (Ownership.classify_owned_iff _ _).mp hclass |>.2.2
    | unsupported gap => simp [hfree, hclass] at h
    | invalid diagnostics => simp [hfree, hclass] at h

end Silmaril.Formats.Sqlite.Integrity.Freelist
