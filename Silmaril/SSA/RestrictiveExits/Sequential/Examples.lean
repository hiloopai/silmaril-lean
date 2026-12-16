module

public import Silmaril.SSA.RestrictiveExits.Sequential.Dispatch
import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Dispatch

/-! Inlining a block under fresh allocation at a strict exit, with two total typings. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Sequential

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Conservativity.Sequential (embed)
open _root_.SSA.HeapTypicality (effects)
open _root_.SSA.BaseStructure (On Rule)

variable {μ : Mode}

namespace Reserved

theorem fresh_iff (a b : ℕ) (h : Heap ℕ) :
    h ∈ freshCell.sat (((), a), b) ↔ h = Heap.single b (.num 0) ∧ b ≠ a :=
  Proofs.fresh_iff a b h

theorem inhabited (a : ℕ) : ∃ b h, h ∈ freshCell.sat (((), a), b) :=
  ⟨a + 1, _, (fresh_iff _ _ _).mpr ⟨rfl, Nat.succ_ne_self _⟩⟩

theorem direct_total : Der (specs ℕ) (effects ℕ) (.reg .tot exit (embed (model ℕ) direct) .emp Fx.detNb) :=
  Proofs.direct_total

theorem routed_total : Der (specs ℕ) (effects ℕ) (.reg .tot exit (embed (model ℕ) routed) .emp Fx.detNb) :=
  Proofs.routed_total

theorem calculation : LEqv routed direct := by
  have e := LEqv.arr_beta jump.wk₁ (.var .z)
  rw [LTm.wk₁_subst₁_var] at e
  exact .op_congr _ (.refl _) e

theorem no_unit : ¬ Admits (specs ℕ) .unit exit (embed (model ℕ) direct) .emp ∧
    ¬ Admits (specs ℕ) .unit exit (embed (model ℕ) routed) .emp :=
  ⟨Proofs.not_unit, fun h => Proofs.not_unit ((admits_iff calculation).mp h)⟩

theorem needs_fresh {R : Rule → Prop} {E : EffAlg (model ℕ)} {ε : E.E ctx} {r : Reg sig ctx ret}
    (eq : LEqv r direct) (d : On (specs ℕ) E R (.reg μ exit (embed (model ℕ) r) .emp ε)) :
    R .opFresh := by
  by_contra no
  exact no_unit.1 ((admits_iff eq).mp (unit_reg no d))

/-- Even the reflexive continuation equation fails at the ordinary post. -/
theorem no_raw_eq (E : EffAlg (model ℕ)) (s : RTm (model ℕ) (.base .loc :: ctx) ret .reg) :
    ¬ Der (specs ℕ) E (.eqReg exit.wk (embed (model ℕ) jump) s raw) :=
  Proofs.no_raw_eq E s

/-- At the actual allocation boundary the equation does hold. -/
theorem inline_block :
    Der (specs ℕ) (effects ℕ) (.eqReg exit (embed (model ℕ) routed) (embed (model ℕ) direct) .emp) :=
  inline_after (f := .alloc) zero jump ⟨_, routed_total⟩

end Reserved
end Silmaril.SSA.RestrictiveExits.Sequential
