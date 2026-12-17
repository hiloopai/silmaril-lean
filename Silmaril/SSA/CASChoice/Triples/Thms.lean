module

public import Silmaril.SSA.CASChoice.Triples.Defs
import Silmaril.Proofs.SSA.CASChoice.Triples

/-! Framed comparisons in the original `RPoolTripleTotalV`. -/

public section
namespace SSA.CASChoice

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A]
    {V U W : RA.View A} {m n k : Mem A} {B C : Finset A} {b d : Bit}
    {P : Set (RA.View A × Mem A)} {Q : Set (Bit × RA.View A × Mem A)}

/-- The outcome with the exit view retained. Even after changing
representative, the only new timestamp belongs to a bound name. -/
theorem representative (h : RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n)
    (eq : Res.mk B (b, U, n) = Res.mk C (d, W, k)) :
    d = b ∧ k = m ∧ V ≤ W ∧ ∃ l ∈ C, V.ts l = 0 ∧ 0 < W.ts l ∧ W = V.set l (W.ts l) :=
  Proofs.representative h eq

/-- No pair of exits matches if the observation includes the main view,
even modulo the original nominal restriction. -/
theorem view_outcomes_disjoint
    (h : RPoolExitsV (machine A) (casPool A, Views.init V) m B b U n)
    (g : RPoolExitsV (machine A) (flipPool A, Views.init V) m C d W k) :
    Res.mk B (b, U, n) ≠ Res.mk C (d, W, k) := by
  intro eq
  obtain ⟨l, inC, _⟩ := (representative h eq).2.2.2
  simp [(flip_run.1 g).1] at inC

/-- Weakest precondition of the actual primitive, quantified over both replies. -/
theorem flip_triple_iff :
    RPoolTripleTotalV (machine A) (flipPool A) P Q ↔ ∀ V p, (V, p) ∈ P → ∀ b, (b, V, p) ∈ Q :=
  Proofs.flip_triple_iff

/-- Every primitive total triple with a view-monotone postcondition
holds for the CAS program, with the same precondition. -/
theorem upward (mono : ∀ b V W p, V ≤ W → (b, V, p) ∈ Q → (b, W, p) ∈ Q)
    (h : RPoolTripleTotalV (machine A) (flipPool A) P Q) :
    RPoolTripleTotalV (machine A) (casPool A) P Q :=
  Proofs.upward mono h

/-- Equality for all tests of the bit, the owned memory and finitely
many view coordinates, over arbitrary frames. No monotonicity premise. -/
theorem triples_iff (hq : FiniteView Q) :
    RPoolTripleTotalV (machine A) (casPool A) P Q ↔ RPoolTripleTotalV (machine A) (flipPool A) P Q :=
  Proofs.triples_iff hq

/-- A monotone, permutation-invariant postcondition distinguishes the
programs. In particular the converse of `upward` fails. -/
theorem separates :
    let Q : Set (Bit × RA.View A × Mem A) := {z | ∃ l, 0 < z.2.1.ts l}
    RPoolTripleTotalV (machine A) (casPool A) Set.univ Q ∧
      ¬ RPoolTripleTotalV (machine A) (flipPool A) Set.univ Q :=
  Proofs.separates

end SSA.CASChoice
