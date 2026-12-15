module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TokSmul.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Safety with the split determined, and names (notes/concurrent/model.md 5.7)

Safety is equivariant, and a thread that knows the names of its part can forget the names that
are not names of its tree or of its part.

* `FinPerm.map_map_inv`, `FinPerm.map_eq_of_fixes`: images of a finite set.
* `supports_map_smul`: a support of `x`, permuted, supports `π • x`.
* `Tree.smul_node_mk`, `Tree.smul_inv_node_mk`: a permutation of a node.
* `Tree.smul_sub_of_supports`: a permutation that fixes a support of a node commutes with its
  subtrees.  `Tree.supports_sub_of_supports`: a support of a node and of a result supports the
  subtree there.
* `Machine.step_smul_ne_none`, `Machine.ActStep.smul`: the steps of an equivariant machine.
* `Precise.smul`: a precise formula, permuted, is precise.
* `SafeD.cast`: safety along equations.
* `SafeD.smul`: safety is equivariant.  `SafeD.smul_image`: the same with the image of the
  postconditions.
* `namesPost`, `namesStop`: a postcondition that does not read the names known, with the names of
  the part known.
* `SafeD.forget_names`: names that are not names of the tree or of the part can be forgotten, and
  at the end the names of the part are known.  `SafeD.names`: the instance with nothing forgotten.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-! ## Names that can be forgotten -/

/-- A postcondition at `ret` that does not read the names known, with the names of the part
known. -/
def namesPost (Q₀ : Set (X × Part 𝔸 W Fml)) : Finset 𝔸 → Set (X × Part 𝔸 W Fml) :=
  fun D => {y | y ∈ Q₀ ∧ supp y.2 ⊆ D}

/-- The same at `stop`. -/
def namesStop (S₀ : Set (Part 𝔸 W Fml)) : Finset 𝔸 → Set (Part 𝔸 W Fml) :=
  fun D => {y | y ∈ S₀ ∧ supp y ⊆ D}

end Machine

end SSA
