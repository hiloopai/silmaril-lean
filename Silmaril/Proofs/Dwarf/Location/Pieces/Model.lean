module

public import Silmaril.Dwarf.Location.Pieces.Model.Defs
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Proofs.Dwarf.Location.Pieces.Observation
import Silmaril.Dwarf.Location.Control.Thms

public section

namespace Silmaril.Proofs.Dwarf.Location.Pieces

open Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Pieces

theorem recover_iff (m : Machine) (fb : Option Nat) (fuel : Nat) (src : Source) (s : Simple) :
    recover m fb fuel src = .ok s ↔ Denotes m fb fuel src s := by
  constructor
  · cases src with
    | direct => intro h; cases h; exact .direct _
    | program p tail =>
      rw [recover, bind_ok]
      rintro ⟨r, hr, hs⟩
      obtain ⟨n, hn, trace⟩ := (Control.eval_iff ..).mp hr
      cases r <;> cases tail <;> cases hs
      · exact .memory hn trace
      · exact .typed hn trace
      · exact .value hn trace
  · intro h
    cases h with
    | direct => rfl
    | memory hn trace | value hn trace | typed hn trace =>
      rw [recover, bind_ok]
      exact ⟨_, (Control.eval_iff ..).mpr ⟨_, hn, trace⟩, rfl⟩

private theorem materialize_iff (m : Machine) (fb : Option Nat) (fuel : Nat)
    (fs : List Fragment) (ps : List Piece) :
    materialize m fb fuel fs = .ok ps ↔ Components m fb fuel fs ps := by
  constructor
  · induction fs generalizing ps with
    | nil => intro h; cases h; exact .nil
    | cons f fs ih =>
      simp only [materialize, bind_ok, recover_iff, pure, Except.pure, Except.ok.injEq]
      rintro ⟨s, hs, xs, hx, rfl⟩
      exact .cons hs (ih _ hx)
  · intro h
    induction h with
    | nil => rfl
    | cons head _ ih =>
      simp [materialize, (recover_iff ..).mpr head, ih, bind, Except.bind, pure, Except.pure]

theorem describe_iff (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat) (d : Description) :
    describe l m fb fuel = .ok d ↔ Describes l m fb fuel d := by
  obtain ⟨size, body⟩ := l
  by_cases h : size = m.size <;> cases body <;> cases d <;>
    simp [describe, Describes, h, bind_ok, pure, Except.pure, recover_iff, materialize_iff]

theorem map_ok {α β ε : Type} (f : ε → β) (x : Except ε α) (a : α) :
    x.mapError f = .ok a ↔ x = .ok a := by cases x <;> simp [Except.mapError]

theorem check_iff (l : Local) (m : Machine) (fb : Option Nat) (fuel : Nat) (e : Expected) :
    check l m fb fuel e = .ok true ↔ TrueWithin l m fb fuel e := by
  simp only [check, observe, bind_ok, describe_iff, map_ok, pure, Except.pure,
    Except.ok.injEq, decide_eq_true_eq, TrueWithin, ← observes_iff]
  constructor
  · rintro ⟨ps, ⟨d, hd, hp⟩, ok⟩
    exact ⟨d, ps, hd, hp, (matches_iff _ _ _ _ _ hp).mp ok⟩
  · rintro ⟨d, ps, hd, hp, ok⟩
    exact ⟨ps, ⟨d, hd, hp⟩, (matches_iff _ _ _ _ _ hp).mpr ok⟩

theorem suffix_iff (s : Suffix) (m : Machine) (fb : Option Nat) (x y : Nat) :
    (s.term x).eval m fb = .ok y ↔ s.Rel m x y := by
  induction s generalizing y with
  | word =>
    simp only [Suffix.term, Expr.eval, Machine.address, Suffix.Rel]
    split <;> grind
  | load =>
    simp only [Suffix.term, Expr.eval, Machine.address, Suffix.Rel]
    split <;> simp_all [bind, Except.bind]; omega
  | cast arg dst re ih =>
    cases re with
    | false =>
      change Expr.eval m fb (.convert dst (arg.term x)) = .ok y ↔ _
      simp only [Expr.eval, Suffix.Rel, bind_ok, pure,
        Except.pure, Except.ok.injEq, ih]
      grind
    | true =>
      change Expr.eval m fb (.reinterpret dst (arg.term x)) = .ok y ↔ _
      simp only [Expr.eval, Suffix.Rel]
      split <;> simp_all

end Silmaril.Proofs.Dwarf.Location.Pieces
