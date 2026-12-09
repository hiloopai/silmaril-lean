module

public import Silmaril.Machine.BPF.Comparison.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Comparison
open Silmaril.Machine.BPF.Comparison Silmaril.Machine.BPF.Verifier

universe u
variable {A : Type u} [DecidableEq A] {entry a : A} {step : Transfer A} {pool cert : List A}

theorem closedAt_iff :
    closedAt step cert a = true ↔ step a ≠ none ∧ (step a).getD [] ⊆ cert := by
  cases e : step a <;> simp [closedAt, e, List.subset_def]

theorem cert_iff : checkCert entry step cert = true ↔
    entry ∈ cert ∧ ∀ a ∈ cert, closedAt step cert a = true := by
  simp [checkCert]

theorem closedAt_mono (sub : cert ⊆ pool) (h : closedAt step cert a) :
    closedAt step pool a :=
  let ⟨valid, succs⟩ := closedAt_iff.mp h
  closedAt_iff.mpr ⟨valid, fun _ hb => sub (succs hb)⟩

private theorem prune_closed (n : Nat) (pool : List A) (enough : pool.length ≤ n) :
    let keep := prune step n pool
    keep ⊆ pool ∧ ∀ a ∈ keep, closedAt step keep a := by
  induction n generalizing pool with
  | zero =>
    have : pool = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, prune]
  | succ n ih =>
    simp only [prune]
    split
    · rename_i stable
      exact ⟨fun _ h => h, List.length_filter_eq_length_iff.mp stable⟩
    · rename_i shrink
      have le := List.length_filter_le (closedAt step pool) pool
      obtain ⟨sub, closed⟩ := ih (pool.filter (closedAt step pool)) (by omega)
      exact ⟨fun _ h => (List.mem_filter.mp (sub h)).1, closed⟩

/-- A valid certificate in the pool survives every elimination round. -/
private theorem survives (ok : checkCert entry step cert) (n : Nat) (sub : cert ⊆ pool) :
    cert ⊆ prune step n pool := by
  induction n generalizing pool with
  | zero => exact sub
  | succ n ih =>
    simp only [prune]
    split
    · exact sub
    · exact ih fun a ha =>
        List.mem_filter.mpr ⟨sub ha, closedAt_mono sub ((cert_iff.mp ok).2 a ha)⟩

theorem pruneCheck_iff : pruneCheck entry step pool = true ↔ Within entry step pool := by
  simp only [pruneCheck, decide_eq_true_eq]
  constructor
  · intro first
    obtain ⟨sub, closed⟩ := prune_closed (step := step) pool.length pool (Nat.le_refl _)
    exact ⟨_, sub, cert_iff.mpr ⟨first, closed⟩⟩
  · rintro ⟨cert, sub, ok⟩
    exact survives ok _ sub (cert_iff.mp ok).1

end Silmaril.Proofs.Machine.BPF.Comparison
