module

public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Embed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules of safety with the split determined (lab-assertions-monad.md 4.2)

The rules of `Thread/SafeLaws.lean`, for `SafeD` of `Thread/Parts.lean`.  There is no total mode, no
level and no lockset.  The nodes `fork` and `newlock` carry their formulas.

* `safeDF_ret`, `safeDF_bot`, `safeDF_base`, `safeDF_stop`, `safeDF_fork`, `safeDF_join`, `safeDF_detach`,
  `safeDF_newlock`, `safeDF_acquire`, `safeDF_release`, `safeDF_destroy`: one unfolding of a tree, for
  any relation, if the names known support it and its clause of `SafeDF` holds.
* `safeD_ret`, `safeD_bot`, `safeD_base`, `safeD_stop`, `safeD_fork`, `safeD_join`, `safeD_detach`,
  `safeD_newlock`, `safeD_acquire`, `safeD_release`, `safeD_destroy`: a tree is safe if its clause holds.
  `⊥` is safe.
* `SafeDF.node_map`: one unfolding of a node, from one unfolding of a node with the same action and
  other subtrees.
* `SafeD.conseq`: weaker postconditions.
* `SafeD.bind`: sequencing.  The postcondition at `stop` is the same for the two trees.
* `framePostD`, `frameStopD`: the postconditions beside a frame.  `SafeDF.frame`: one unfolding beside
  a frame.  `SafeD.frame`: the frame rule.  The frame is any part.  At `fork` the frame goes to the
  parent.  The part that a node gives up is the same beside the frame.
* `SafeD.dagger`: the rule for loops.  A loop that does not end is safe.

A child of a `fork` is safe for an empty postcondition at `ret`.  So in the rules for `bind` and for
`dagger` nothing is asked of the second tree for it.

A tree of the model is a thread tree with formulas and with no thread node.

* `Tree.thrF`: a tree over `S`, read over `thrSigF 𝔸 Fml S`.  The action `⟨k, v⟩` is `⟨.inl k, v⟩`.
* `thrF_ret`, `thrF_bot`, `thrF_node`, `thrF_node_mk`, `thrF_bind`, `thrF_dagger`: it keeps the
  operations.  `smul_thrF`, `thrF_supports`: it is equivariant, and a support of a tree supports its
  image.
* `forget_thrF`: with its formulas forgotten it is `Tree.thr`.  `forget_bind`, `forget_dagger`:
  forgetting the formulas keeps sequencing and loops.
* `Safe.safeD`: a tree of the model that is safe with nothing shared (`Par/Safe.lean`) is safe as
  a thread tree with the split determined, with any tokens.  The tokens are the same at the end.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## The trees of the model as thread trees with formulas -/

namespace Tree

section Embed

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X Y : Type u}

/-- A tree of the model as a thread tree with formulas: the action `⟨k, v⟩` is `⟨.inl k, v⟩`. -/
noncomputable def thrF (c : Tree S.R X) : Tree (thrSigF 𝔸 Fml S).R X :=
  mapSig (fun a : S.Act => (⟨.inl a.kind, a.arg⟩ : (thrSigF 𝔸 Fml S).Act)) (fun _ => Equiv.refl _) c

end Embed

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X] {Y : Type u} [Nominal 𝔸 Y]

/-! ## The frame rule -/

/-- A postcondition at `ret` beside a frame. -/
def framePostD (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (f : Part 𝔸 W Fml) :
    Finset 𝔸 → Set (X × Part 𝔸 W Fml) :=
  fun D => {y | ∃ p, Join p f y.2 ∧ (y.1, p) ∈ Q D}

/-- A postcondition at `stop` beside a frame. -/
def frameStopD (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (f : Part 𝔸 W Fml) :
    Finset 𝔸 → Set (Part 𝔸 W Fml) :=
  fun D => {y | ∃ p, Join p f y ∧ p ∈ Sp D}

end Machine

end SSA
