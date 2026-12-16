module

public import Silmaril.SSA.Refinement.NaturalOrder.Defs
public import Silmaril.SSA.Refinement.NaturalOrder.Sequence
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Wait

/-! Singleton annotations do not suffice in partial mode.
Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §1.3, N7. -/

public section

namespace SSA.Refinement.NaturalOrder.N7

open SepAlg
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

theorem singleton : sem (emptyF A) = {emp} := rfl

/-- The partial invariant checks the numeral even though the child never stops. -/
theorem safe_iff (n : ℕ) (P : Set (Val A × Part A (Heap A) (Std.Fml A))) :
    (M).SafeDRev sem (fun _ => P) (fun _ => ∅) D (wait n) emp ↔ (.num n, emp) ∈ P :=
  Proofs.safe_iff n P

/-- Includes the open observations of divergence and infinite interaction. -/
theorem equiv_bot (n : ℕ) :
    Pool.EquivSRev M sem (fun _ => ∅) D (wait n) ⊥ emp :=
  Proofs.equiv_bot n

/-- No reachable outbox contains a return. By `live_return`, no run reaches
the parent return node after the join either. -/
theorem no_return (n : ℕ) :
    Outbox.Valid M sem (fun _ => ∅) (fun _ => ∅) D (wait n) emp :=
  Outbox.valid_constant (equiv_bot n).1 monotone_const
    (Outbox.valid_of_safe monotone_const monotone_const (Machine.safeD_botRev ..))

/-- N7 fails invariance of annotated safety under open pool equality. -/
theorem separation :
    Pool.EquivSRev M sem (fun _ => ∅) D (wait 1) (wait 0) emp ∧
    (M).SafeDRev sem (fun _ => {z | z.1 = .num 0}) (fun _ => ∅) D (wait 0) emp ∧
    ¬ (M).SafeDRev sem (fun _ => {z | z.1 = .num 0}) (fun _ => ∅) D (wait 1) emp :=
  ⟨(equiv_bot 1).trans (equiv_bot 0).symm, (safe_iff 0 _).mpr rfl,
    fun h => Nat.one_ne_zero (Val.num.inj ((safe_iff 1 _).mp h))⟩

end SSA.Refinement.NaturalOrder.N7
