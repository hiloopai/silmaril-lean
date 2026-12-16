module

public import Silmaril.Dwarf.Location.Pieces.Values.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location.Pieces

open Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Pieces

theorem assemble_iff (ps : List Part) (x : Nat) (h : ∀ p ∈ ps, Fits p) :
    assemble ps = some x ↔ Digits ps x := by
  induction ps generalizing x with
  | nil => simp [assemble, Digits, eq_comm]
  | cons p ps ih =>
    have fit := h p (by simp)
    have tail : ∀ q ∈ ps, Fits q := fun q hq => h q (by simp [hq])
    let b := 2 ^ p.slice.bits
    have pos : 0 < b := Nat.two_pow_pos _
    change assemble (p :: ps) = some x ↔ p.value = some (x % b) ∧ Digits ps (x / b)
    rw [← ih _ tail]
    cases hv : p.value with
    | none => simp [assemble, hv]
    | some v =>
      have lt : v < b := fit v hv
      cases ht : assemble ps with
      | none => simp [assemble, hv, ht]
      | some t =>
        simp [assemble, hv, ht]
        change v + b * t = x ↔ v = x % b ∧ t = x / b
        constructor
        · rintro rfl
          simp [Nat.add_mul_div_left _ _ pos, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]
        · rintro ⟨rfl, rfl⟩
          exact Nat.mod_add_div x b

theorem piece_fits (piece : Piece) (m : Machine) (fb : Option Nat) (p : Part)
    (h : piece.read m fb = .ok p) : Fits p := by
  obtain ⟨src, bits, off⟩ := piece
  cases src <;> simp only [Piece.read, bind, Except.bind, pure, Except.pure] at h
  all_goals repeat' first | contradiction | split at h
  all_goals cases Except.ok.inj h
  all_goals simp [Fits, Nat.mod_lt _ (Nat.two_pow_pos _)]

theorem bind_ok {α β ε : Type} {m : Except ε α} {f : α → Except ε β} {x : β} :
    (m >>= f) = .ok x ↔ ∃ a, m = .ok a ∧ f a = .ok x := by
  cases m <;> simp [bind, Except.bind]

private theorem all_fit (pieces : List Piece) (m : Machine) (fb : Option Nat)
    (ps : List Part) (h : pieces.mapM (fun p => p.read m fb) = .ok ps) :
    ∀ p ∈ ps, Fits p := by
  induction pieces generalizing ps with
  | nil => cases h; simp
  | cons a xs ih =>
    simp only [List.mapM_cons, bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨p, hp, rest, hr, rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨piece_fits _ _ _ _ hp, ih rest hr⟩

theorem matches_iff (d : Description) (m : Machine) (fb : Option Nat)
    (e : Expected) (ps : List Part) (h : d.read m fb e.bits = .ok ps) :
    e.Matches ps ↔ Agrees e ps := by
  have fit : ∀ p ∈ ps, Fits p := by
    cases d with
    | whole =>
      simp only [Description.read, bind_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨p, hp, rfl⟩ := h
      simpa using piece_fits _ _ _ _ hp
    | composite xs =>
      simp only [Description.read] at h
      split at h
      · cases h
      · exact all_fit xs m fb ps h
  simp only [Expected.Matches, Agrees, assemble_iff ps e.value fit]

end Silmaril.Proofs.Dwarf.Location.Pieces
