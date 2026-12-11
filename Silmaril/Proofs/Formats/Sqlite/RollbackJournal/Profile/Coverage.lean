module

public import Silmaril.Formats.Sqlite.RollbackJournal.Profile.Defs
import Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.RollbackJournal.Profile
open Silmaril.Formats.Sqlite.RollbackJournal

private theorem hasPage {b : ByteArray} {j : Journal} (v : Valid b j) (p : Nat) :
    (j.pageRead p).isSome ↔ p ∈ j.records.map (·.number) := by
  simp only [Option.isSome_iff_exists, v.pageRead_iff, List.mem_map]
  constructor
  · rintro ⟨_, rec, mem, eq, _⟩
    exact ⟨rec, mem, eq⟩
  · rintro ⟨rec, mem, eq⟩
    exact ⟨_, rec, mem, eq, rfl⟩

theorem count_iff {b : ByteArray} {j : Journal} (v : Valid b j) {n : Nat}
    (size : j.originalSize? = some n) :
    Silmaril.PageRead.HasCount j.pageRead n ↔ j.records.length = n := by
  obtain ⟨first, head, sz⟩ := Option.map_eq_some_iff.mp size
  let nums := j.records.map (·.number)
  let full := List.range' 1 n
  have nd : nums.Nodup := v.nodup
  have mem (p : Nat) : p ∈ full ↔ 0 < p ∧ p ≤ n := by
    simp only [full, List.mem_range'_1]; omega
  have sub : nums ⊆ full := by
    intro p hp
    obtain ⟨bs, read⟩ := Option.isSome_iff_exists.mp ((hasPage v p).mpr hp)
    obtain ⟨_, lo, hi, _⟩ := v.pageRead_success head read
    exact (mem p).mpr ⟨lo, sz ▸ hi⟩
  constructor
  · intro count
    have rev : full ⊆ nums := fun p hp => (hasPage v p).mp ((count p).mpr ((mem p).mp hp))
    have fnd : full.Nodup := List.nodup_range'
    have eq := Nat.le_antisymm (nd.length_le_of_subset sub) (fnd.length_le_of_subset rev)
    simpa [nums, full] using eq
  · intro len p
    rw [hasPage v p, ← mem p]
    refine ⟨fun hp => sub hp, fun hp => ?_⟩
    by_contra missing
    have bigger : (p :: nums).Nodup := List.nodup_cons.mpr ⟨missing, nd⟩
    have within : p :: nums ⊆ full := by
      intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact hp
      · exact sub h
    have impossible := bigger.length_le_of_subset within
    simp [nums, full, len] at impossible
    omega

theorem recognize_dense_iff (maxBytes : Nat) (b : ByteArray) (j : Journal) :
    recognizeDense? maxBytes b = some j ↔ b.size ≤ maxBytes ∧ Dense b j := by
  simp only [recognizeDense?, Option.filter_eq_some_iff, beq_iff_eq, recognize?_iff, Dense]
  constructor
  · rintro ⟨⟨le, v⟩, size⟩
    exact ⟨le, v, _, size, (count_iff v size).mpr rfl⟩
  · rintro ⟨le, v, n, size, count⟩
    exact ⟨⟨le, v⟩, by rwa [(count_iff v size).mp count]⟩

end Silmaril.Proofs.Formats.Sqlite.RollbackJournal.Profile
