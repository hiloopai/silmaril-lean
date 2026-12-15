module

public import Silmaril.SSA.Krishnaswami.Seg.SegHom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Agreement along frames is equality of the segments (model 5.8; theorems, part E)

`c ⊑_∥ c'` on `{h}` (`RefNom`): beside each environment with names, from each state whose frame
fits `h`, what `c` shows `c'` shows.  Here this is the order of the segments, at each environment,
and `≈_∥` (`AgreeNom`) is their equality.

* `RefNom.le`, `AgreeNom.segFam_eq`: from the runs to the segments.  The ends are taken beside
  `E.marks`.
* `Env.names E`: the environment `E` with the names it made in its state.  The segments do not
  say which of the names bound in an end the environment made; `RefNom` does (`AExitsTo`).  At
  `Env.names E` the names made are in the state at the end, so the segments say it.  Its states
  are `E.Q × Finset 𝔸`, so the universe of `𝔸` is at most that of the parts.
* `refNom_of_le`: from the segments to the runs, when `s` has the names of the two trees and of
  the part.
* `refNom_iff_le`, `agreeNom_iff_segFam`, `agreeNom_iff_segFam_of_supports`: the two together.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## From the segments to the runs -/

section Backward

universe a v

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{max a v}} {W : Type (max a v)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Env

/-- The environment `E` with the names it made in its state. -/
def names (E : Env 𝔸 W) : Env 𝔸 W where
  Q := E.Q × Finset 𝔸
  frame s := E.frame s.1
  move s N acc s' := E.move s.1 N acc s'.1 ∧ s'.2 = s.2 ∪ N

/-- A state of `E.names`. -/
@[reducible] def withNames (E : Env 𝔸 W) (q : E.Q) (K : Finset 𝔸) : E.names.Q := (q, K)

/-- The permutations act on the state and on the names made. -/
instance namesAction (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.names.Q where
  smul π s := ((π • (s : E.Q × Finset 𝔸).1, (s : E.Q × Finset 𝔸).2.map π.toEmbedding) :
    E.Q × Finset 𝔸)
  one_smul s := Prod.ext (one_smul (FinPerm 𝔸) (s : E.Q × Finset 𝔸).1)
    (FinPerm.map_eq_of_fixes fun _ _ => rfl)
  mul_smul π σ s := Prod.ext (mul_smul π σ (s : E.Q × Finset 𝔸).1) (by
    show Finset.map (π * σ).toEmbedding _ = Finset.map π.toEmbedding (Finset.map σ.toEmbedding _)
    rw [Finset.map_map]
    rfl)

end Env

end Backward

end SSA
