module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Example.Defs

/-! The inline spelling of the observed block in Neel Krishnaswami’s base language.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.JointExits
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg ObservedBlock.Example
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N]

/-- Inline the free at the observation, keeping the same input, output and actions. -/
noncomputable def inlined (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) : Parameters.Code N Params :=
  { code N k with c := .op .alloc (numT k) (.observe Addr (footprint N k) (dispose N (Addr :: Params))) }

end SSA.BasePreservation.JointExits
