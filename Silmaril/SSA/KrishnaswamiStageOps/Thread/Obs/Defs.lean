module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.Obs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Obs.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section LParts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-! ## A set of parts that does not read the lockset -/

/-- The set of parts of the calculus does not read the lockset of the obligation token: with a
part it has the part with the token at every lockset. -/
def NoLockset (A : Set (LPart 𝔸 W Fml)) : Prop :=
  ∀ (q : LPart 𝔸 W Fml) (O : Finset ℕ), q ∈ A → ((q.1, q.2.set O) : LPart 𝔸 W Fml) ∈ A

end LParts

end SSA
