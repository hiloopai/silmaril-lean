module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.Atomic.SafeLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/SafeLoop.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The loop law of RA-safety with clauses (notes/concurrent/ra/cas.md 5.2)

The rule for loops for `RSafeX`, for every machine over the signature with views, every meaning of
the formulas at a view, and every family of clauses.  It is `RSafeD.dagger` (`RA/SafeLoop.lean`)
with the clauses of the family: a node of a kind with a clause goes along `XCl.mono` and `XCl.grow`.

* `RSafeXF.node_map`: one unfolding of a node, from one unfolding of a node with the same action
  and other subtrees.  For a node of an old kind it is `RSafeDF.node_map`; for a node of a kind with
  a clause it is the clause, which is monotone in what follows, with the names known then above the
  names known now.
* `RSafeX.dagger`: **the loop law**.  The body is RA-safe from each result, view and part of the
  invariant, for the postcondition of the loop or the invariant again.  Then the loop is RA-safe
  from each of them.  A loop that does not end is safe.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {Y : Type} [Nominal 𝔸 Y]
  {E : XFam 𝔸 S Mem Fml}

/-! ## A node with the same action and other subtrees -/

/-- One unfolding of a node, from one unfolding of a node with the same action.  The subtrees of
the first node are in `R₀`; those of the other node are asked to be in `R`: for the postconditions
of the node, and, for the child of a `fork`, for the postconditions of a child. -/
theorem RSafeXF.node_map {R₀ : RSafeRel 𝔸 S Mem Fml X} {R : RSafeRel 𝔸 S Mem Fml Y}
    {Q : RPostQ 𝔸 Mem Fml X} {Q' : RPostQ 𝔸 Mem Fml Y} {Sp Sp' : RPostS 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : RSafeXF MR semR E R₀ Q Sp D V (Tree.node a κ) p)
    (hstop : (V, p) ∈ Sp D → (V, p) ∈ Sp' D)
    (hmain : ∀ D' V' r p', D ⊆ D' → R₀ Q Sp D' V' (κ r) p' → R Q' Sp' D' V' (κ' r) p')
    (hchild : ∀ D' V' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ => ∅) (stopPost semR Qf) D' V' (κ r) p' →
      R (fun _ => ∅) (stopPost semR Qf) D' V' (κ' r) p') :
    RSafeXF MR semR E R Q' Sp' D V (Tree.node a κ') p :=
  RSafeXF.proof_node_map hsup hF hstop hmain hchild

/-- **The loop law.**  The body is RA-safe from each result, view and part of the invariant, for
the postcondition of the loop or the invariant again.  A loop that does not end is safe.  A child
of a `fork` of the body runs the rest of the loop; it does not return, so nothing is asked of the
loop for it. -/
theorem RSafeX.dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : RPostQ 𝔸 Mem Fml Y} {J : RPostQ 𝔸 Mem Fml X}
    {Sp : RPostS 𝔸 Mem Fml}
    (hc : ∀ D x V p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → supp (𝔸 := 𝔸) V ⊆ D →
      (x, V, p) ∈ J D → RSafeX MR semR E (fun D => sumPost (Q D) (J D)) Sp D V (c x) p)
    {D : Finset 𝔸} {x : X} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (x, V, p) ∈ J D) :
    RSafeX MR semR E Q Sp D V (Tree.dagger c x) p :=
  RSafeX.proof_dagger hcs hc hsc hx hV hm

end RAV

end SSA
