module

public import Silmaril.Calculi.Forth.Control.Category.Defs
import Silmaril.Proofs.Calculi.Forth.Control.Regions

/-! # Closure of the framed interface and realization by compiled code -/

public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open CategoryTheory
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open ForspControlCategory (Entries Port Arrow Bounded sourceRel)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {m n l : Nat} {a : Entries Φ m} {p q : Program α Φ} {f : Arrow α W m n} {g : Arrow α W n l}

private theorem frame_injective (xs : List (Cell α)) : Function.Injective (frame (m := m) (W := W) xs) := by
  rintro ⟨⟨i, hi⟩, x, s⟩ ⟨⟨j, hj⟩, y, t⟩ eq
  simp only [frame, Effects.Store.mk.injEq, List.cons.injEq, Cell.jump.injEq, and_true] at eq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
  rfl

theorem realizes_eq (h : Realizes rel p f) : targetRel rel p m n = f := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨i, j⟩
  refine (h [] i (frame [] j)).trans ?_
  constructor
  · rintro ⟨y, hy, eq⟩
    exact (frame_injective [] eq).symm ▸ hy
  · exact fun hj => ⟨j, hj, rfl⟩

theorem realizes_nil : Realizes rel [] (𝟙 (Port α W m)) := by
  intro xs i out
  refine (run_nil (rel := rel) (st := frame xs i)).trans ?_
  exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩

theorem realizes_append (hp : Realizes rel p f) (hq : Realizes rel q g) :
    Realizes rel (p ++ q) (f ≫ g) := by
  intro xs i out
  refine (run_append (rel := rel) (p := p) (q := q) (st := frame xs i)).trans ?_
  constructor
  · rintro ⟨mid, first, next⟩
    obtain ⟨j, hj, rfl⟩ := (hp xs i mid).mp first
    obtain ⟨o, ho, eq⟩ := (hq xs j out).mp next
    exact ⟨o, ⟨j, hj, ho⟩, eq⟩
  · rintro ⟨o, ⟨j, hj, ho⟩, eq⟩
    exact ⟨frame xs j, (hp xs i _).mpr ⟨j, hj, rfl⟩, (hq xs j out).mpr ⟨o, ho, eq⟩⟩

theorem compile_realizes (H : Exact rel input instr) (ha : Bounded input instr a n) :
    Realizes rel (compile a) (sourceRel input instr a n) := by
  rintro xs ⟨i, x, s⟩ out
  refine (compile_iff (xs := xs) (x := x) (s := s) H a i).trans ?_
  constructor
  · rintro ⟨k, y, t, ev, eq⟩
    exact ⟨(⟨k, ha _ _ _ _ _ _ ev⟩, y, t), ev, eq⟩
  · rintro ⟨⟨j, y, t⟩, ev, eq⟩
    exact ⟨j.val, y, t, ev, eq⟩

end Silmaril.Calculi.Forth.Control.Proofs
