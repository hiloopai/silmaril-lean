module

public import Silmaril.Logic.Lem.Recursion.Iteration.Ordered.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Ordered

/-! # Finite convergence and the least pre-fixed point above the initial state -/

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Loop.Grows
open Semantics.Domain
variable {α : Type} {D : Type*} {L : Loop α} {v : α → D} {x y : α}

section
variable [SemilatticeSup D] {f : D → D} (h : L.Grows v f)
include h

/-- A strictly growing failed step suffices, even for a nonmonotone transformation. -/
theorem wellFounded (w : WellFounded (fun a b : D => b < a)) : WellFounded L.Follows :=
  Proofs.wellFounded h w

theorem bounds (mono : Monotone f) (x : α) (j : Nat) :
    v x ≤ v (L.bounded j x) ∧ ∀ z, v x ≤ z → f z ≤ z → v (L.bounded j x) ≤ z :=
  Proofs.bounds h mono x j

theorem least (mono : Monotone f) (t : L.Trace x y) :
    IsLeastPrefixedPoint (fun z => f z ⊔ v x) (v y) :=
  Proofs.least h mono t

end

variable [CompleteLattice D] {f : D →o D} (h : L.Grows v f)
include h

theorem trace_lfp (t : L.Trace x y) : v y = Parameterized.lfp (seeded f) (v x) :=
  IsLeastPrefixedPoint.eq_lfp (f := OrderHom.curry (seeded f) (v x)) (h.least f.monotone t)

theorem hit_iff (x : α) (j : Nat) :
    L.hit x j = true ↔ v (L.bounded j x) = Parameterized.lfp (seeded f) (v x) := by
  refine ⟨fun ok => h.trace_lfp (L.trace_iff.mpr ⟨j, rfl, ok⟩), fun eq => (h.test _).mpr ?_⟩
  rw [eq]
  exact le_sup_left.trans (OrderHom.curry (seeded f) (v x)).isLeastPrefixedPoint_lfp.prefixed

theorem domain_iff (x : α) :
    L.Domain x ↔ ∃ j, v (L.bounded j x) = Parameterized.lfp (seeded f) (v x) := by
  simp only [← h.hit_iff, Domain, L.trace_iff, hit, exists_comm (α := α) (β := Nat), exists_eq_left']

theorem completion_lfp {g : α → α} (ok : L.Completes g) (dom : L.Domain x) :
    v (g x) = Parameterized.lfp (seeded f) (v x) := by
  obtain ⟨y, t⟩ := dom
  rw [ok x y t]
  exact h.trace_lfp t

end Silmaril.Logic.Lem.Recursion.Iteration.Loop.Grows
