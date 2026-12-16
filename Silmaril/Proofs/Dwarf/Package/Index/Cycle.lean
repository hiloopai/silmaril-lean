module

public import Silmaril.Dwarf.Package.Defs

public section
namespace Silmaril.Proofs.Dwarf.Package.Index

open Silmaril.Dwarf.Package
variable {k m sig i j : Nat}

theorem advance : bucket m sig (i + 1) = (bucket m sig i + stride m sig) % m := by
  simp [bucket, Nat.add_mul, Nat.add_assoc]

theorem coprime (size : m = 2^k) : Nat.Coprime m (stride m sig) := by
  have odd : stride m sig % 2 = 1 := by simp [stride]
  have hc : Nat.Coprime 2 (stride m sig) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec, odd]
    decide
  exact size.symm ▸ hc.pow_left k

theorem distinct (size : m = 2^k) (hi : i < m) (hj : j < m)
    (eq : bucket m sig i = bucket m sig j) : i = j := by
  have le : ∀ x y, x < m → bucket m sig x = bucket m sig y → x ≤ y := by
    intro x y hx h
    unfold bucket at h
    have hm := Nat.sub_mod_eq_zero_of_mod_eq h
    have hz : m ∣ (x - y) * stride m sig := by
      rw [Nat.sub_mul]
      apply Nat.dvd_of_mod_eq_zero
      simpa only [Nat.add_sub_add_left] using hm
    have hd := (coprime size).dvd_of_dvd_mul_right hz
    have hlt : x - y < m := by omega
    have hmod := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
  exact Nat.le_antisymm (le _ _ hi eq) (le _ _ hj eq.symm)

theorem cycle (size : m = 2^k) (hj : j < m) :
    ∃ i, i < m ∧ bucket m sig i = j ∧
      ∀ n, n < m → bucket m sig n = j → n = i := by
  let orbit := (List.range m).map (bucket m sig)
  have unique : orbit.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro a b ha hb he
    simp [orbit] at ha hb he
    exact distinct size ha hb he
  have occurs : j ∈ orbit := by
    by_cases h : j ∈ orbit
    · exact h
    have more : (j :: orbit).Nodup := List.nodup_cons.mpr ⟨h, unique⟩
    have sub : j :: orbit ⊆ List.range m := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_range.mpr hj
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have := more.length_le_of_subset sub
    simp [orbit] at this; omega
  obtain ⟨i, hi, he⟩ := List.mem_map.mp occurs
  exact ⟨i, List.mem_range.mp hi, he, fun n hn h =>
    distinct size hn (List.mem_range.mp hi) (h.trans he.symm)⟩

end Silmaril.Proofs.Dwarf.Package.Index
