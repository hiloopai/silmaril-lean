module

public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.SafeLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeLoop.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The loop law of RA-safety (notes/concurrent/ra/cas.md 5.2)

The rule for loops for `RSafeD`, natively: for any machine over the signature with views, any
meaning of the formulas at a view, and any postconditions.  It is `Machine.SafeD.dagger`
(`Thread/SafeDLaws.lean`) with a view.  Nothing here uses SC safety.

* `RSafeD.dagger`: **the loop law**.  The invariant is a postcondition: a set of results, views and
  parts for the names known.  The body is RA-safe from each result, view and part of the invariant,
  for the postcondition of the loop or the invariant again (`sumPost`, `Run/Iter.lean`, at the
  pairs of a view and a part).  Then the loop is RA-safe from each of them.  A loop that does not
  end is safe.  A child of a `fork` of the body runs the rest of the loop; it does not return, so
  nothing is asked of the loop for it.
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

/-- **The loop law.**  The body is RA-safe from each result, view and part of the invariant, for
the postcondition of the loop or the invariant again.  A loop that does not end is safe.  A child
of a `fork` of the body runs the rest of the loop; it does not return, so nothing is asked of the
loop for it. -/
theorem RSafeD.dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : RPostQ 𝔸 Mem Fml Y} {J : RPostQ 𝔸 Mem Fml X}
    {Sp : RPostS 𝔸 Mem Fml}
    (hc : ∀ D x V p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → supp (𝔸 := 𝔸) V ⊆ D →
      (x, V, p) ∈ J D → RSafeD MR semR (fun D => sumPost (Q D) (J D)) Sp D V (c x) p)
    {D : Finset 𝔸} {x : X} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (x, V, p) ∈ J D) :
    RSafeD MR semR Q Sp D V (Tree.dagger c x) p :=
  RSafeD.proof_dagger hcs hc hsc hx hV hm

end RAV

end SSA
