module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The read-only predicate on segments (notes/concurrent/model.md 5.12)

A segment is read-only at a part if, from the part in every frame, it does not fault and it agrees
along frames with `⊥` or with one `ret`.  So beside every environment it shows nothing but its
result, and it leaves the state.

* `psiRo M`: the predicate, `Ψ_ro`.  The names known for the agreement are those known for the
  segment and those of the state.
* `AgreeNom.segEnd`: the exit of a tree that agrees with `ret x`, from the part in a frame, is an end
  of the segment, at the part.
* `psiRo_safe`, `psiRo_ret`, `psiRo_frame`, `psiRo_bind`, `psiRo_dagger`: the laws.
* `segLaws_ro`: they are `SegLaws`.
* `psiRo_smul`: the predicate is carried by every permutation.

For `;`, the first tree agrees with `⊥`, and so does the sequence, or with `ret x`, and then the
sequence agrees with the second tree at `x`.  For a loop, each round from a state of the invariant
agrees with `⊥` or with one `ret`, at the one state: so the loop agrees with a loop whose rounds
are `⊥` or `ret`, and such a loop is `⊥` or `ret`.  The result of a round is fixed by the round, so
the rounds of the second loop are carried by the permutations with those of the first.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- `Ψ_ro`: from the part in every frame, the tree does not fault, and it agrees along frames with
`⊥` or with one `ret`. -/
def psiRo (M : Machine 𝔸 S W) : M.SegPred := fun Z _ D c h => ∀ g w, Join h g w →
  ¬ M.Faults c w ∧
    (M.AgreeNom (D ∪ supp w) c ⊥ w ∨ ∃ x : Z, M.AgreeNom (D ∪ supp w) c (Tree.ret x) w)

variable {M : Machine 𝔸 S W} {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

/-! ## Loops -/

section Loop

variable (M) in
open Classical in
/-- The body of the loop of `ret`s and `⊥`s that a read-only loop agrees with, at the state `w`:
at `x`, the `ret` that `f x` agrees with, or `⊥` if there is none. -/
noncomputable def roBody (f : X → Tree S.R (Y ⊕ X)) (s : Finset 𝔸) (w : W) (x : X) :
    Tree S.R (Y ⊕ X) :=
  if hx : ∃ r, M.AgreeNom (s ∪ supp x) (f x) (Tree.ret r) w then Tree.ret (Classical.choose hx)
  else ⊥

end Loop

end Machine

end SSA
