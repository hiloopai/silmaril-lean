module

public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeNames.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# RA-safety and names (notes/concurrent/ra/cas.md 5.2)

The laws of names for `RSafeD`, natively: for any machine over the signature with views and any
meaning of the formulas at a view.  They are the laws of `Thread/SafeDNames.lean` with a view.
Nothing here uses SC safety.

* `RPrecise.smul`: a precise formula, permuted, is precise.
* `RSafeD.cast`: RA-safety along equations.
* `RSafeD.smul`: RA-safety is equivariant, for an equivariant machine and an equivariant meaning of
  the formulas.  The view is permuted with the tree and the part.
* `RSafeD.names`: at the end the names of the part are known, if they are at the start.  For any
  postconditions.  It asks (W1) of the memories and nothing else: after an action the thread knows
  the names of the whole memory, and its part is a part of it.
* `namesPostR`, `namesStopR`: a postcondition that does not read the names known, with the names of
  the part known.
* `RSafeD.forget_names`: names that are not names of the tree, of the view, of the part or of the
  postconditions can be forgotten, and at the end the names of the part are known.  A name that a
  step shows and that is forgotten is exchanged for one that is not, by equivariance.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-! ## Names that can be forgotten -/

/-- A postcondition at `ret` that does not read the names known, with the names of the part
known. -/
def namesPostR (Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)) : RPostQ 𝔸 Mem Fml X :=
  fun D => {y | y ∈ Q₀ ∧ supp y.2.2 ⊆ D}

/-- The same at `stop`. -/
def namesStopR (S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)) : RPostS 𝔸 Mem Fml :=
  fun D => {y | y ∈ S₀ ∧ supp y.2 ⊆ D}

end RAV

end SSA
