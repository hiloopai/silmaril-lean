module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidLe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidEx.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# A tree that is valid on runs and is not safe (invariant-safety.md 1.3, (N5); (H4))

`fjThen P r` is `fork[P, P] (ret ()) (a. join a; r)`: the child stops at once with the part that it got,
and the parent joins it and goes on with `r`.  Let `p` be a part of `P`.

* `fjThen_safeD`: it is safe with `p` for a postcondition, if `r` is safe for it with every part of `P`.
* `fjThen_validRuns`: **it is valid on runs** with `p` for a postcondition, if `r` is safe for it with
  `p`, and safe for any result with every part of `P`.  It is equal to `r` in the order, by `fork-join`;
  `r` is valid on runs, being safe; and the order carries validity down (`LeS.validRuns`).
* `fjThen_not_safeD`: **it is not safe** with `p` for a postcondition, if `r` is not safe for it with
  some part of `P`: after the `join`, safety asks the rest from every part of `P`.
* `fjRet_validRuns`, `fjRet_not_safeD`: the case `r = ret x`, for the postcondition "the part at the end
  is `p`", when `P` has another part.
* `fjBot P x` is `fork[P, P] ⊥ (a. join a; ret x)`: the child does not stop, and no run passes the `join`
  ((N7)).  `fjBot_equivS`: it is equal to `⊥` in the order, so two such trees with different results are
  equal (`fjBot_equivS_fjBot`).  `fjBot_validRuns`: it is valid on runs for every postcondition.
  `fjBot_not_safeD`: it is not safe for a postcondition that does not have `x`, though `P` has one part.

So the two readings of a triple differ on a pair of equal programs, and validity on runs is the
one that the equality keeps.  `SC/Std/ValidNotSafe.lean` has the instance of the standard model.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- `fork[P, P] (ret ()) (a. join a; r)`. -/
noncomputable abbrev fjThen (P : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (r : Tree (thrSigF 𝔸 Fml S).R X) : Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node ⟨.inr .fork, (P, P)⟩
    (fjK κs (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) r)

variable {P : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {x : X} {p p₁ : Part 𝔸 W Fml} {D : Finset 𝔸}

/-! ## A child that does not stop (invariant-safety.md 1.3, (N7)) -/

/-- `fork[P, P] ⊥ (a. join a; ret x)`: the child does not stop, so no run passes the `join`. -/
noncomputable abbrev fjBot (P : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X) (x : X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node ⟨.inr .fork, (P, P)⟩
    (fjK κs (⊥ : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) (Tree.ret x))

end Pool

end SSA
