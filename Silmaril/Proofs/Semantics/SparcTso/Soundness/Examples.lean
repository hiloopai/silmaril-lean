module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Main
public import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms
import Mathlib.Tactic.FinCases

/-!
# Regression: the candidate order of a buffered write and its flush

`x̄:=1 → x:=1` (`PomsetFootprintExamples.flushPomset`) with its unique `ω`. The
flushing properties hold, the pomset has no reads, and the candidate order of
`Λ = [x̄:=1, x:=1]` is TSO-consistent with `U(P) = {x:=1}` from the global part of the
footstep `PomsetFootprintExamples.flush_mem`, with no open obligation.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState
open PomsetFootprintExamples

theorem flush_buf_eq_zero (a : Fin 2) (h : (flushPomset.label a).IsBufWrite) : a = 0 := by
  fin_cases a
  · rfl
  · exact h.elim

theorem flush_write_eq_one (a : Fin 2) (h : (flushPomset.label a).IsWrite) : a = 1 := by
  fin_cases a
  · exact h.elim
  · rfl

/-- The `ω` of `x̄:=1 → x:=1`. -/
def flushBalancing : Balancing flushPomset where
  toIso :=
    { toEquiv :=
        { toFun := fun _ => ⟨1, trivial⟩
          invFun := fun _ => ⟨0, trivial⟩
          left_inv := fun a => Subtype.ext (flush_buf_eq_zero a.1 a.2).symm
          right_inv := fun a => Subtype.ext (flush_write_eq_one a.1 a.2).symm }
      lt_iff := fun a b => by
        show (1 : Fin 2).val < (1 : Fin 2).val ↔ a.1.val < b.1.val
        rw [flush_buf_eq_zero a.1 a.2, flush_buf_eq_zero b.1 b.2]; simp
      label_eq := fun a => by
        have := flush_buf_eq_zero a.1 a.2
        show flushPomset.label 1 = Act.unbuffer (flushPomset.label a.1)
        rw [this]; rfl }
  lt_apply := fun b => by
    show b.1.val < (1 : Fin 2).val
    rw [flush_buf_eq_zero b.1 b.2]; decide

theorem flush_lin : Lin flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)] :=
  ⟨PomsetFootprintExamples.flush_gamma, by simp⟩

theorem flushBalancing_flushed : flushBalancing.Flushed where
  fork := fun b a₂ _ hb ha₂ _ h₂ _ _ => by
    rw [flush_buf_eq_zero b hb] at h₂
    fin_cases a₂
    · exact absurd h₂ (by decide)
    · exact (ha₂ trivial).elim
  join := fun b _ c hb _ hc h _ _ => by
    rw [flush_buf_eq_zero b hb] at h
    fin_cases c
    · exact absurd h (by decide)
    · exact (hc trivial).elim
  readComparable := fun _ r _ hr _ => by
    fin_cases r <;> exact hr.elim

theorem flush_no_read (r : Fin 2) (x : Unit) (v : ℕ) : flushPomset.label r ≠ .read x v := by
  fin_cases r <;> simp

/-- The candidate order of `[x̄:=1, x:=1]` is TSO-consistent with `U(x̄:=1 → x:=1)`. -/
theorem flush_tsoConsistent :
    TsoConsistent (unbuffer flushPomset) (flushBalancing.candOrder flush_lin.1.pos)
      fun x => (union (gl () 0) (bf () .zero) : BState Unit ℕ) (.glob x) :=
  tsoConsistent_of_at flushBalancing flush_lin _ flushBalancing_flushed
    (fun r x v h => absurd h (flush_no_read r x v))
    (fun r x v h => absurd h (flush_no_read r x v))
    (fun r x v h => absurd h (flush_no_read r x v))

end Silmaril.Proofs.Semantics.SparcTso.Soundness
