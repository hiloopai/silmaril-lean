module

public import Silmaril.SSA.Krishnaswami.Thread.TEqSmul.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqTrans.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type is transitive, and forgets names ((G5) (a), (K3) (i))

* `Gives.change`: what the clause of a thread node gives does not depend on the names known, but
  for a new name being apart from them.
* `TEq.endRel_comp`: two related pairs of ends with the same middle are related, for the names
  that the two outer ends know: the names of the middle are renamed apart from what the clause of
  the node gives.
* `TEq.trans'`: the composite of `c ≈_T c'` knowing `D₁` and `c' ≈_T c''` knowing `D₂` is
  `c ≈_T c''` knowing `D`, for any `D ⊆ D₁ ∪ D₂` at which `c` and `c''` are safe.  The
  postconditions of the two equalities are any: the relation reads the postconditions only in the
  two safeties.
* `TEq.trans`: (G5) (a), transitivity.
* `TEq.forget`: names can be forgotten, if the two trees are safe with fewer names known.
* `TEq.forget_names`: the form of (K3) (i): names that are not names of the trees, of the part or of
  the postconditions are forgotten, and at the end the names of the part are known.

## Hypotheses

The middle tree of a composite makes names of its own, which the two outer trees do not know:
an end of its first segment knows them, so the two equalities relate the continuations of a
thread node knowing them, and the composite must relate the continuations of the outer trees
without them.  A name that the clause of the node gives later (the id of a child, a new lock) may
be one of them, so the middle is renamed, by `TEq.smul`, after the name is given.  The safety of
the outer trees is not renamed and not weakened by this: it is carried beside the two equalities.
It is carried through a thread node by `SafeDF.gives`, the fact that the clause gives one thing,
which is for parts whose locks have precise formulas (`LocksPrecise`); and from the names that
safety knows at an end to the names known at the two ends, which is for postconditions that are
monotone in the names known.  Reflexivity has the same two hypotheses.

The first segments are composed by `RelNom.trans` and brought to the names `D` by
`RelNom.forget`; no run along a frame is opened here.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D₁ D₂ : Finset 𝔸} {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

variable (M sem) in
/-- The relation of the coinduction: `c` and `c''` are equal at the type to a middle tree, knowing
names that together have `D`, and both are safe knowing `D`. -/
def TransRel : TEqRel 𝔸 S W Fml X := fun Q Sp D c c'' p =>
  ∃ (c' : Tree (thrSigF 𝔸 Fml S).R X) (D₁ D₂ : Finset 𝔸)
    (Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)),
    D ⊆ D₁ ∪ D₂ ∧ M.TEq sem Q₁ Sp₁ D₁ c c' p ∧ M.TEq sem Q₂ Sp₂ D₂ c' c'' p ∧ Monotone Q ∧
      Monotone Sp ∧ supp p ⊆ D ∧ LocksPrecise sem p ∧ M.SafeD sem Q Sp D c p ∧
      M.SafeD sem Q Sp D c'' p

end Machine

end SSA
