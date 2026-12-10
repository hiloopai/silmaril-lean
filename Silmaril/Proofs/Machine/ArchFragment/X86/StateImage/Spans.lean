module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Defs

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.StateImage
open Silmaril.Machine.ArchFragment.X86.StateImage

theorem bounded (fs : List Field) (off : Nat) (s : Nat × Field)
    (h : s ∈ Layout.spans.go off fs) :
    off ≤ s.1 ∧ s.1 + s.2.size ≤ off + (fs.map Field.size).sum := by
  induction fs generalizing off with
  | nil => simp [Layout.spans.go] at h
  | cons f fs ih =>
    simp only [Layout.spans.go, List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · simp
    · obtain ⟨lo, hi⟩ := ih _ h
      omega

theorem ordered (fs : List Field) (off : Nat) :
    (Layout.spans.go off fs).Pairwise (fun a b => a.1 + a.2.size ≤ b.1) := by
  induction fs generalizing off with
  | nil => simp [Layout.spans.go]
  | cons f fs ih =>
    simp only [Layout.spans.go, List.pairwise_cons]
    exact ⟨fun s h => (bounded fs _ s h).1, ih _⟩

end Silmaril.Proofs.Machine.ArchFragment.X86.StateImage
