module

public import Silmaril.SSA.RunCong.Closed.TokenNames.Defs
import Silmaril.Proofs.SSA.RunCong.Closed.TokenNames

/-!
# Which names does (P5) need?

An independent counterexample to substituting the tree triple for safety
in the old deadlock theorem without checking the start. Neel Krishnaswami's
SC heap satisfies I0, W1, equivariance and NoInvent.
-/

public section

namespace SSA.RunCong.Closed.TokenNames

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

attribute [local instance] resourceAlg

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)

/-- Each formula selects at most one subpart of any whole. -/
theorem precise (R : Formula) : Precise sem R := Proofs.precise R

/-- The interpretation respects permutations, including those moving the hidden name. -/
theorem equivariant (π : FinPerm ℕ) (R : Formula) (p : Resource) (h : p ∈ sem R) :
    π • p ∈ sem (π • R) :=
  Proofs.equivariant π R p h

/-- The main id, every run-token id, and the heap support are known.
The part itself also names 2 inside a formula. -/
theorem reserved : 0 ∈ names ∧ (token 1 2).2.2.2.dom ⊆ names ∧
    supp (𝔸 := ℕ) (token 1 2).1 ⊆ names ∧ ¬ supp (𝔸 := ℕ) (token 1 2) ⊆ names :=
  Proofs.reserved

/-- The initial tree satisfies (R). Its pool fits, but can be stuck
at the smaller reservation. The scheduler can neither fault nor block. -/
theorem counterexample :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) names program (token 1 2) ∧
      FitsAt sem initial emp (token 1 2) ∧
      StuckAt M sem (Pool.Env.still PUnit emp) names initial .unit .unit ∧
      ¬ (M).withSched.Faults (run (St.init program.forget)) emp ∧
      ¬ (M).withSched.Blocked (run (St.init program.forget)) emp :=
  ⟨Proofs.valid, Proofs.fits, Proofs.stuck, Proofs.scheduler⟩

/-- The failure is already at initialization. This fitting state is
outside the starts quantified over by the valid tree triple. -/
theorem not_valid_here : ¬ Valid M sem (Pool.Env.still PUnit emp)
    (fun _ => Set.univ) (fun _ => ∅) 0 (names, initial, .unit) :=
  Proofs.not_valid_here

end SSA.RunCong.Closed.TokenNames
