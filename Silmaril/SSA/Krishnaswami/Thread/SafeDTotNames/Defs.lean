module

public import Silmaril.SSA.Krishnaswami.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDTotNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Safety with the split determined and with levels, and names (notes/concurrent/model.md 5.7)

The laws of `Thread/SafeDNames.lean` for the least relation: safety with levels is equivariant, and
a thread that knows the names of its part can forget the names that are not names of its tree or of
its part.

* `NoHeld.smul`: a part with no held cell, permuted, has no held cell.
* `Machine.step_smul_ne_empty`: an action that has an outcome has one after a permutation.
* `SafeDTot.smul`: safety with levels is equivariant, for a level that does not read names.
* `namesPostT`, `namesStopT`: a postcondition that does not read the names known, with the names of
  the part known.
* `SafeDTot.forget_names`: names that are not names of the tree or of the part can be forgotten,
  and at the end the names of the part are known.  `SafeDTot.names`: the instance with nothing
  forgotten.

Both are by induction on the least relation.  In `SafeDTot.forget_names` a name that the tree
makes, and that is among the names to forget, is exchanged for a new one: the induction hypothesis
is used at the new name, and equivariance brings the thread back.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

/-! ## Names that can be forgotten -/

/-- A postcondition at `ret` that does not read the names known, with the names of the part
known. -/
def namesPostT (Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)) : PostT 𝔸 W Fml X :=
  fun O D => {y | y ∈ Q₀ O ∧ supp y.2 ⊆ D}

/-- The same at `stop`. -/
def namesStopT (S₀ : Finset ℕ → Set (Part 𝔸 W Fml)) : PostP 𝔸 W Fml :=
  fun O D => {y | y ∈ S₀ O ∧ supp y ⊆ D}

end Machine

end SSA
