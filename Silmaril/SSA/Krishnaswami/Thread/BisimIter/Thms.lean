module

public import Silmaril.SSA.Krishnaswami.Thread.BisimLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.BisimIter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/BisimIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The bisimulation of the first segment: uniformity, and loops ((G4))

* `Bisim.unif`: `~` is closed under the rule of uniformity: if `f (t z) ~ g z ; (id + t)` at
  every `z` then `f† (t z) ~ g† z` at every `z`.  The states of the two loops are of two types.
* `Bisim.dagger`: `~` is kept by loops.  It is uniformity at `t = id`.

The proof of uniformity is a coinduction up to names and up to `~` on the left.  The relation
`UnifRel` has the pairs `a`, `e ; [ret, g†]` with `a ~ e ; [ret, f† ∘ t]`: the rest of a round of
`g`, with the loop of `f` or the loop of `g` after it.  The first segment of the first tree is
that of `e ; [ret, f† ∘ t]` up to `~` at the ends; the first segments of `e ; [ret, f† ∘ t]` and
of `e ; [ret, g†]` are the first segment of `e` and then, at an exit that goes round, the first
segments of the two loops (`unif_loop`).  These are loops of trees of the machine
(`Tree.cut_dagger`), with states of two types, and they agree by `RelNom.dagger` of
`Par/RelNomIter.lean`, which is for two types of states: the invariant is that the state of the
first is `t` of the state of the second.  A round of the two (`unif_body`) is the hypothesis, with
what an end of a round asks after it: the round of `f` at `t z` agrees with the round of
`g z ; (id + t)` up to `~` at the ends, and that with the round of `g` at `z`, end by end.

No lemma here opens a run along frames.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

namespace Machine

variable {M : Machine 𝔸 S W} {f : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
  {g : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {t : Z → X} {s₀ : Finset 𝔸}

/-- `~` is closed under the rule of uniformity: if `f (t z) ~ g z ; (id + t)` at every `z`, then
`f† (t z) ~ g† z` at every `z`.  The bodies and `t` have a finite support. -/
theorem Bisim.unif (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : FunSupports (↑s₀ : Set 𝔸) f) (hg : FunSupports (↑s₀ : Set 𝔸) g)
    (ht : FunSupports (↑s₀ : Set 𝔸) t)
    (h : ∀ z, M.Bisim (f (t z)) (Tree.bind (g z)
      (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun z' => Tree.ret (Sum.inr (t z')))))
    (z : Z) : M.Bisim (Tree.dagger f (t z)) (Tree.dagger g z) :=
  Bisim.proof_unif hE hI hW hf hg ht h z

/-- `~` is kept by loops: bodies with a finite support that are related at every state have
related loops. -/
theorem Bisim.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {f g : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    (hf : FunSupports (↑s₀ : Set 𝔸) f) (hg : FunSupports (↑s₀ : Set 𝔸) g)
    (h : ∀ x, M.Bisim (f x) (g x)) (x : X) : M.Bisim (Tree.dagger f x) (Tree.dagger g x) :=
  Bisim.proof_dagger hE hI hW hf hg h x

end Machine

end SSA
