module

public import Silmaril.Formats.Sqlite.Integrity.Freelist.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Freelist

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity Silmaril.Formats.Sqlite.Integrity.Freelist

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

end Silmaril.Proofs.Formats.Sqlite.Integrity.Freelist
