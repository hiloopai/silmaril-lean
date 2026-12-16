module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.TEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqUnif.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# Equality at a type is closed under the rule of uniformity ((G5) of notes/concurrent/theorems.md)

The rule `fix-unif` of the equational theory (notes/concurrent/equations.md, 4.6): a loop at the
states `X` and a loop at the states `Z`, with a function `τ : X → Z` that runs no code.  If a round
of the first loop, with `τ` after the state that goes round, is equal at the type to a round of the
second loop from the image of the state, then the first loop is equal at the type to the second
loop from the image of the state.

* `TEq.unif`: `J` is an invariant of the loop `c` at `X`, and `J'` of the loop `c'` at `Z`: each
  body is safe from each part of its invariant, for the postcondition of the loop or the invariant
  again.  From each part of `J`, the round `c x ; [inl, inr ∘ τ]` is equal at the type to the round
  `c' (τ x)`, for the postcondition of the loop or `J'`.  Then `c† x` and `c'† (τ x)` are equal at
  the type, from each part of `J`.  Nothing is asked that relates `J` and `J'`.

The congruence for loops, `TEq.dagger` of `Thread/TEqIter.lean`, is the case where `τ` is the
identity.

The proof is the coinduction of the congruence for loops, with the states of the two loops related
by `τ` and not equal.  The relation `UnifRel` has the pairs `e ; [ret, c†]` and `e' ; [ret, c'†]`,
for `e` safe and `e ; [inl, inr ∘ τ]` equal to `e'` at the type: the rest of a round and then the
loop.  A pair is of the thread of the loop, or of a child that a round forks.

Two things are new.

* The two rests have results of two types.  Equality at the type relates the first segments of
  `e ; [inl, inr ∘ τ]` and of `e'`; the first of them is the first segment of `e` with a function
  of its ends after it (`unifEnd`).  So the first segments of `e` and `e'` agree, with ends that
  the function takes to related ends: `RelNom.of_map_ret`, with the names known at the two ends
  kept, which the relation at a thread node reads.
* A result of `e` that goes round is a state `x` with a part, and equality at the type gives the
  state `τ x` with the same part, in `J'`.  The premise is for the parts of `J` at `x`.  The safety
  of `e` gives it: safety follows the same run to its end (`SafeD.aexits`), and at a thread node it
  holds of every part that the clause of the node gives (`SafeDF.gives`).

The first segment of a loop is a loop of trees of the machine (`Tree.cut_dagger`), so the segments
agree by `RelNom.dagger` of `Par/RelNomIter.lean`, whose two loops have states of two types: the
invariant on the two states is that the second is `τ` of the first, in `J` with the part, with
their names known.

* `AExits.map_ret`, `AExits.of_map_ret`: the runs of `c ; ret ∘ φ` that exit are those of `c`,
  with the same names.
* `RelNom.of_map_ret`: if `c ; ret ∘ φ` and `c'` agree up to `ρ`, then `c` and `c'` agree up to
  `ρ` after `φ`, told the same names.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
  {τ : X → Z}

/-! ## The rule of uniformity -/

/-- (G5), the rule of uniformity.  `J` is an invariant of the loop `c` at the states `X`, and `J'`
of the loop `c'` at the states `Z`: each body is safe from each part of its invariant, for the
postcondition of the loop or the invariant again.  From each part of `J`, a round of `c` with `τ`
after the state that goes round is equal at the type to a round of `c'` from the image of the
state, for the postcondition of the loop or `J'`.  Then the loop `c†` is equal at the type to the
loop `c'†` from the image of the state, from each part of `J`.  The postconditions and the
invariants are monotone in the names known. -/
theorem TEqRev.unif (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hJ : Monotone J) (hJ' : Monotone J') (hSp : Monotone Sp)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (hτ : FunSupports (↑sc : Set 𝔸) τ)
    (hs : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    (hs' : ∀ D z p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, p) ∈ J' D →
      M.SafeDRev sem (fun D => sumPost (Q D) (J' D)) Sp D (c' z) p)
    (h : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.TEqRev sem (fun D => sumPost (Q D) (J' D)) Sp D
        (Tree.bind (c x)
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun x' => Tree.ret (Sum.inr (τ x'))))
        (c' (τ x)) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.TEqRev sem Q Sp D (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  TEqRev.proof_unif hE hI hW hQ hJ hJ' hSp hc hc' hτ hs hs' h hsc hx hm

end Machine

end SSA
