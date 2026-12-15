module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolForget.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The pool order forgets names that the trees do not have ((K3) (i), for pools)

`c ≤ c'` when the names `D ∪ s` are known gives `c ≤ c'` when `D` is known, if `D` supports the two
trees.  The order when `D` is known is asked from more starts: the names known at a start need
not have `s`.  A run from such a start may make names of `s`.  It is renamed, as it goes, to a run
that makes none, which is a run from the start with `s` known besides; and a run with more names
known is a run with fewer.

* `more_sim`: a run beside an environment with names is, renamed, a run with the names `s` known
  besides.  The renaming fixes the names known at the start.
* `fewer_sim`: a run is a run from fewer names known.
* `Ends.rename`: as `Covers.rename`.
* `ShowsLeS.forget`: what is shown when `D ∪ s` is known is shown when `D` is.
* `LeS.forget`, `EquivS.forget`: the same for `≤` and `≃`, for trees that are safe knowing `D`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The image of a set by a product of permutations. -/
theorem map_mul_perm (ρ π : FinPerm 𝔸) (B : Finset 𝔸) :
    B.map (ρ * π).toEmbedding = (B.map π.toEmbedding).map ρ.toEmbedding := by
  ext a
  rw [FinPerm.mem_map, FinPerm.mem_map, FinPerm.mem_map, mul_inv_rev, FinPerm.mul_apply]

section Sims

variable {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

/-- A state of a run, and the state of the run renamed in which the names `s` are known besides.
The renaming fixes `D₀`, the names known at the start. -/
def MoreRel (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₀ s : Finset 𝔸)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  D₀ ⊆ u.1 ∧ Known E u.1 u.2.1 u.2.2 ∧
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧
      v = (u.1.map π.toEmbedding ∪ s, π • u.2.1, π • u.2.2)

end Sims

end Pool

end SSA
