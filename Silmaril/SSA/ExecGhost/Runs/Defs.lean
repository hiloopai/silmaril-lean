module

public import Silmaril.SSA.ExecGhost.Pools.Thms

/-! # The four scheduler observations in Neel Krishnaswami's *ssa-v2* -/

@[expose] public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [NomSepAlg 𝔸 W]

/-- Exit values and final physical states are compared modulo private names.
All four observations quantify existentially over schedules. -/
structure SameRuns (M : Machine 𝔸 S W) (σ τ : St 𝔸 S X) (w : W) : Prop where
  exits : ∀ o, M.withSched.ExitsTo (run σ) w o ↔ M.withSched.ExitsTo (run τ) w o
  faults : M.withSched.Faults (run σ) w ↔ M.withSched.Faults (run τ) w
  blocked : M.withSched.Blocked (run σ) w ↔ M.withSched.Blocked (run τ) w
  diverges : M.withSched.Diverges (run σ) w ↔ M.withSched.Diverges (run τ) w

end SSA.ExecGhost
