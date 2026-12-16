module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.ContextsComparison.UpTo.Thms

/-!
# Separated inputs in Neel Krishnaswami's concurrent SSA calculus

New derivations for §4.8 of `notes/concurrent/equations.md` in *ssa-v2*.
For the source pin and credits see [the notice](../../../NOTICES/KrishnaswamiSSA).
-/

@[expose] public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- The ghost footprint, the primitive's heap assertion and an arbitrary
concurrent remainder. Setting the remainder to `.top` gives the §4.8 guard. -/
noncomputable def input (Q R : Assn (model 𝔸) Γ) (F : CAssn (thr 𝔸) Γ) : CAssn (thr 𝔸) Γ :=
  (liftA (thr 𝔸) Q).star ((liftA (thr 𝔸) R).star F)

theorem input_eq (Q R : Assn (model 𝔸) Γ) (F : CAssn (thr 𝔸) Γ) :
    input Q R F = (liftA (thr 𝔸) (Q.star R)).star F := by
  rw [input, liftA_star, star_assoc]

theorem input_swap (Q R : Assn (model 𝔸) Γ) (F : CAssn (thr 𝔸) Γ) :
    input Q R F = input R Q F := by
  rw [input_eq, input_eq, star_comm Q R]

end SSA.HavocDerivations
