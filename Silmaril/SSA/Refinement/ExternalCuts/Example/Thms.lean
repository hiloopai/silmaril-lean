module

public import Silmaril.SSA.Refinement.ExternalCuts.Example.Defs
public import Silmaril.SSA.Refinement.ExternalCuts.Fork.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.Le.Thms

import Silmaril.Proofs.SSA.Refinement.ExternalCuts.Example

/-!
# The typed run equation at a half share

Independent application of Neel Krishnaswami's ssa-v2 typing and choice laws.
-/

public section

namespace SSA.ExternalCuts.HalfLock

open Designated.Ref Designated.SC Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open RunOrder.Ref (CDerOn)
open Nom SepAlg
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The parent takes the handle. The child gets exactly the lock assertion
and the level-one obligation, as required by the fork rule. -/
theorem spawn_typed {c : Code 𝔸} {ε : Fx} (h : Typed c ε) :
    Typed (spawn c) (Fx.both Fx.nbOnly (Fx.both ε Fx.one)) :=
  Proofs.spawn_typed h

/-- The omission branch has a derivation with the standard nonblocking predicate. -/
theorem quiet_typed : ∃ ε, Typed (quiet (𝔸 := 𝔸)) ε ∧ ε.has .nb :=
  Proofs.quiet_typed (𝔸 := 𝔸)

/-- The lock branch is partially typed at precisely the same interface. -/
theorem waiting_typed : ∃ ε, Typed (waiting (𝔸 := 𝔸)) ε :=
  Proofs.waiting_typed (𝔸 := 𝔸)

/-- The choice itself is typed without `eq-effect`. -/
theorem mixed_typed : ∃ ε, Typed (mixed (𝔸 := 𝔸)) ε :=
  Proofs.mixed_typed (𝔸 := 𝔸)

/-- Soundness for the actual safety and effect clauses of this typing. -/
theorem typed_sound {c : Code 𝔸} {ε : Fx} (h : Typed c ε) :
    CValidReg n1Ty c n1Pre ∧ CEffReg (effSem 𝔸) n1Ty c n1Pre ε :=
  Proofs.typed_sound h

theorem quiet_den (γ : (model 𝔸).env context) :
    (quiet (𝔸 := 𝔸)).den γ = Pool.forkN (halfF.at γ) (halfF.at γ) ⊥ (fun _ => ⊥) :=
  Proofs.quiet_den γ

theorem waiting_den (γ : (model 𝔸).env context) :
    (waiting (𝔸 := 𝔸)).den γ = Pool.forkN (halfF.at γ) (halfF.at γ)
      (Pool.acquireN (lockName γ) (Pool.releaseN (lockName γ) ⊥)) (fun _ => ⊥) :=
  Proofs.waiting_den γ

/-- Pointwise refinement with all five observations and the original input quantifiers. -/
theorem waiting_le_quiet : PoolLeAtR (waiting (𝔸 := 𝔸)) quiet n1Pre :=
  Proofs.waiting_le_quiet (𝔸 := 𝔸)

/-- Semantic equality in the **revised** standard equation model. -/
theorem mixed_eq_quiet : CEqReg (RunOrder.SC.Std.poolEq 𝔸) n1Ty mixed quiet n1Pre :=
  Proofs.mixed_eq_quiet (𝔸 := 𝔸)

/-- The comparison side passes the generator requirement at every predicate. -/
theorem quiet_effect (π : Pred) : CutEffect π (quiet (𝔸 := 𝔸)) :=
  Proofs.quiet_effect π

end

end SSA.ExternalCuts.HalfLock
