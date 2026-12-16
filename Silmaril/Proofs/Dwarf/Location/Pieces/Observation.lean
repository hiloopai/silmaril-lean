module

public import Silmaril.Dwarf.Location.Pieces.Values.Defs
import Silmaril.Proofs.Dwarf.Location.Pieces.Values

public section

namespace Silmaril.Proofs.Dwarf.Location.Pieces

open Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Pieces

theorem obtains_iff (f : Piece) (m : Machine) (fb : Option Nat) (p : Part) :
    f.read m fb = .ok p ↔ Obtains m fb f p := by
  obtain ⟨s, n, k⟩ := f
  by_cases valid : n = 0 ∨ n > maxBits
  · simp [Piece.read, valid, Obtains, bind, Except.bind]; grind
  have pos : 0 < n := by omega
  have le : n ≤ maxBits := by omega
  cases s <;>
    simp [Piece.read, Obtains, fragment, valid, pos, le, bind_ok, pure,
      Except.pure, Nat.shiftRight_eq_div_pow]
  case register r =>
    cases hr : m.reg r <;> split <;>
      simp [Machine.register, require, hr, bind, Except.bind, pure, Except.pure] <;> grind
  case value ty e =>
    split <;> simp [bind_ok] <;> grind
  case implicit => split <;> simp [bind, Except.bind] <;> grind
  all_goals grind

private theorem obtains_all (fs : List Piece) (ps : List Part) (m : Machine) (fb : Option Nat) :
    fs.mapM (fun f => f.read m fb) = .ok ps ↔ ObtainsAll m fb fs ps := by
  constructor
  · induction fs generalizing ps with
    | nil => intro h; cases h; exact .nil
    | cons f fs ih =>
      simp only [List.mapM_cons, bind_ok, pure, Except.pure, Except.ok.injEq]
      rintro ⟨p, hp, tail, ht, rfl⟩
      exact .cons ((obtains_iff ..).mp hp) (ih _ ht)
  · intro h
    induction h with
    | nil => rfl
    | cons head _ ih =>
      rw [List.mapM_cons, (obtains_iff ..).mpr head, ih]
      rfl

theorem observes_iff (d : Description) (m : Machine) (fb : Option Nat) (bits : Nat)
    (ps : List Part) : d.read m fb bits = .ok ps ↔ Observes d m fb bits ps := by
  cases d with
  | whole =>
    simp only [Description.read, Observes, bind_ok, pure, Except.pure,
      Except.ok.injEq, obtains_iff]
    grind
  | composite fs =>
    simp only [Description.read, Observes]
    split
    · simp [bind, Except.bind]; grind
    · rw [obtains_all]; grind

end Silmaril.Proofs.Dwarf.Location.Pieces
