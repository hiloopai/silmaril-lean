module

public import Silmaril.SSA.RunEffectStarts.Defs

/-! A standard heap assertion for **Neel Krishnaswami**'s fitting-start
question at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`,
`notes/concurrent/invariant-safety.md` §7.10 (L1). -/

public section

namespace SSA.RunEffects.Starts.Proofs

open Nom Pool SepAlg Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- A fitting start exists exactly when the protected address is not already owned. -/
theorem heap_start_iff (D : Finset A) (h : Heap A) (ℓ b : A) :
    HasStart (model A).sig X (thr A).sem D (withLock h ℓ (protectedCell b)) ↔ b ∉ h.dom := by
  have state : ∀ r ∈ (thr A).sem (protectedCell b), r.2 = emp := by
    rintro r ⟨v, rfl⟩
    rfl
  rw [hasStart_withLock_iff state]
  constructor
  · rintro ⟨_, v, y, ⟨val, eq⟩, join⟩ hit
    have hv : v = Heap.single b val := congrArg Prod.fst eq
    subst v
    exact Finset.disjoint_left.mp join.1 hit (by simp)
  · intro fresh
    exact ⟨thr_precise _, Heap.single b (.num 0), _, ⟨.num 0, rfl⟩, Heap.join_single fresh _⟩

private theorem at_env (ℓ a b : A) :
    (ownsWithLock (A := A)).at (((PUnit.unit, b), a), ℓ) =
      ⟨.star (.ptAny a) (.lock 1 zero_lt_one le_rfl ℓ (.ptAny b) 0), 1⟩ := by
  let γ : (model A).env context := (((PUnit.unit, b), a), ℓ)
  change (⟨.star (.ptAny ((model A).val (.var (.s .z)) γ))
    (.lock 1 zero_lt_one le_rfl ((model A).val (.var .z) γ)
      (.ptAny ((model A).val (.var (.s (.s .z))) γ)) 0), 1⟩ : SSA.Std.Fml A) = _
  repeat' first | rw [Designated.SC.Std.val_var_s] | rw [Designated.SC.Std.val_var_z]

/-- Both the assertion and its lock invariant have inhabitants even when
the two addresses are equal. -/
theorem ownsWithLock_nonempty (ℓ a b : A) :
    ((ownsWithLock (A := A)).assn.sat (((PUnit.unit, b), a), ℓ)).Nonempty ∧
      ((thr A).sem (protectedCell b)).Nonempty := by
  let v : Val A := .num 0
  let h := Heap.single a v
  let R := protectedCell b
  refine ⟨⟨(withLock h ℓ R, .none), ?_, rfl⟩, ⟨SSA.Std.statePart (Heap.single b v), v, rfl⟩⟩
  rw [at_env]
  exact ⟨SSA.Std.statePart h, cell (Heap A) ℓ (LCell.full false R),
    ⟨v, rfl⟩, rfl, withLock_join h ℓ R⟩

/-- At every member of this standard assertion the only obstruction
to starting is aliasing of the two heap addresses. -/
theorem assertion_start_iff (D : Finset A) {ℓ a b : A} {q : LPart A (Heap A) (thr A).Fml}
    (hq : q ∈ (ownsWithLock (A := A)).assn.sat (((PUnit.unit, b), a), ℓ)) :
    HasStart (model A).sig X (thr A).sem D q.1 ↔ a ≠ b := by
  have h : q.1 ∈ (thr A).sem (ownsWithLock.at (((PUnit.unit, b), a), ℓ)) := hq.1
  rw [at_env] at h
  obtain ⟨_, _, ⟨v, rfl⟩, rfl, join⟩ := h
  have eq : q.1 = withLock (Heap.single a v) ℓ (protectedCell b) :=
    join_func join (withLock_join _ _ _)
  rw [eq, heap_start_iff]
  simp [eq_comm]

end SSA.RunEffects.Starts.Proofs
