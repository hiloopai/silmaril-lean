module

public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqIter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type is a congruence for loops ((G5) (c) of notes/concurrent/theorems.md, loops)

* `TEq.dagger`: let the bodies `c x` and `c' x` be equal at the type from each part of an invariant
  `J`, for the postcondition of the loop at a result that leaves it and `J` again at a result that
  goes round.  Then the loops `c† x` and `c'† x` are equal at the type, from each part of `J`.  The
  postconditions and the invariant are monotone in the names known, as for sequencing
  (`TEq.bind`).

The proof is a coinduction, as that of `TEq.bind`.  The relation `DagRel` has the pairs
`e ; [ret, c†]` and `e' ; [ret, c'†]`, for `e` and `e'` equal at the type: the rest of a round and
then the loop.  A pair is of the thread of the loop, or of a child that a round forks, which does
not return to the loop.

The first segment of such a pair is the first segment of `e` and then, at an exit of `e` that goes
round, the first segment of the loop (`Tree.cut_bind`).  The first segment of a loop is a loop of
trees of the machine (`Tree.cut_dagger`): a round is the first segment of a round and what its end
asks (`Tree.cutLoop`).  It may have many rounds, and it need not end.  So the segments agree by
the congruence of agreement with related ends for loops, `RelNom.dagger` of `Par/RelNomIter.lean`:
the invariant on the two states is that they are the same state, in `J` with the part, with their
names known; the results that leave the loop of segments are ends, related as `≈_T` asks.

No lemma here opens a run along frames.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {c c' : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}

/-- (G5) (c), loops.  `J` is an invariant: the bodies are equal at the type from each part of
`J`, for the postcondition of the loop or `J` again.  Then the loops are equal at the type, from
each part of `J`.  The postconditions and the invariant are monotone in the names known. -/
theorem TEq.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hJ : Monotone J) (hSp : Monotone Sp)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.TEq sem (fun D => sumPost (Q D) (J D)) Sp D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.TEq sem Q Sp D (Tree.dagger c x) (Tree.dagger c' x) p :=
  TEq.proof_dagger hE hI hW hQ hJ hSp hc hc' h hsc hx hm

end Machine

end SSA
