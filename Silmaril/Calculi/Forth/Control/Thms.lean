module

public import Silmaril.Calculi.Forth.Control.Defs
public import Silmaril.Calculi.Forth.Effects.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Regions

/-! # Preservation and reflection of every finite successful Forth store -/

public section
namespace Silmaril.Calculi.Forth.Control

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
local notation "Eval" => Isotope.LambdaSSA.Semantics.Region.Eval

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {n k : Nat} {xs : List (Cell α)} {s t : W} {out : Store α W} {x y : Value α}

theorem spec_exact : Exact (spec input instr) input instr := fun _ _ _ => Iff.rfl

theorem handler_exact (f : Op α Φ W) :
    Exact (Effects.graph (handler input f)) input (fun op a s b t => f op a s = some (b, t)) :=
  Proofs.handler_exact f

/-- A suffix receives the entire successful store. -/
theorem exec_append (p q : Program α Φ) :
    Effects.Exec rules rel (.start (p ++ q) xs s) (.ok out) ↔
      ∃ mid : Store α W, Effects.Exec rules rel (.start p xs s) (.ok mid) ∧
        Effects.Exec rules rel (.start q mid.stack mid.world) (.ok out) :=
  Proofs.run_append (st := ⟨xs, s⟩)

section Relational
variable (H : Exact rel input instr)
include H

theorem term_iff (a : Tm Φ) :
    Effects.Exec rules rel (.start (openCode (term a)) xs s) (.ok out) ↔
      ∃ y t, Isotope.LambdaSSA.Semantics.Tm.Eval instr input a s y t ∧ out = ⟨.val y :: xs, t⟩ :=
  Proofs.term_iff H a

/-- Open regions, including nested mutually recursive block tables. -/
theorem region_iff (r : Region Φ) :
    Effects.Exec rules rel (.start (openCode (region r)) xs s) (.ok out) ↔
      ∃ k y t, Eval instr input r s k y t ∧ out = ⟨.jump k y :: xs, t⟩ :=
  Proofs.region_iff H r

theorem entry_iff (r : Region Φ) :
    Effects.Exec rules rel (.start (entry r) (.val x :: xs) s) (.ok out) ↔
      ∃ k y t, Eval instr (extend input x) r s k y t ∧ out = ⟨.jump k y :: xs, t⟩ :=
  Proofs.entry_iff H r

theorem entry_at (r : Region Φ) :
    Effects.Exec rules rel (.start (entry r) (.val x :: xs) s) (.ok ⟨.jump k y :: xs, t⟩) ↔
      Eval instr (extend input x) r s k y t := by
  rw [entry_iff H]
  simp only [Effects.Store.mk.injEq, List.cons.injEq, Cell.jump.injEq, and_true, ← and_assoc, exists_eq_right']

/-- Valid entry tags select exactly their own region. No bound on the
external exit is needed until programs are linked. -/
theorem compile_iff (a : Fin n → Region Φ) (i : Fin n) :
    Effects.Exec rules rel (.start (compile a) (.jump i.val x :: xs) s) (.ok out) ↔
      ∃ k y t, Eval instr (extend input x) (a i) s k y t ∧ out = ⟨.jump k y :: xs, t⟩ :=
  Proofs.compile_iff H a i

theorem compile_at (a : Fin n → Region Φ) (i : Fin n) :
    Effects.Exec rules rel (.start (compile a) (.jump i.val x :: xs) s) (.ok ⟨.jump k y :: xs, t⟩) ↔
      Eval instr (extend input x) (a i) s k y t := by
  rw [compile_iff H a i]
  simp only [Effects.Store.mk.injEq, List.cons.injEq, Cell.jump.injEq, and_true, ← and_assoc, exists_eq_right']

end Relational

theorem executable (f : Op α Φ W) (p : Program α Φ) :
    (∃ fuel, Effects.run rules (handler input f) fuel (.start p xs s) = .inl (.ok out)) ↔
      Effects.Exec rules (Effects.graph (handler input f)) (.start p xs s) (.ok out) := by
  simp only [← Effects.run_terminal_iff, Effects.Exec]
  exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i, Nat.le_refl i, h⟩⟩

theorem run_region_iff (f : Op α Φ W) (r : Region Φ) :
    (∃ fuel, Effects.run rules (handler input f) fuel (.start (openCode (region r)) xs s) = .inl (.ok out)) ↔
      ∃ k y t, Eval (fun op a s b t => f op a s = some (b, t)) input r s k y t ∧
        out = ⟨.jump k y :: xs, t⟩ :=
  (executable f _).trans (region_iff (handler_exact f) r)

end Silmaril.Calculi.Forth.Control
