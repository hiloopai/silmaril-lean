module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeNode.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≤` at a thread node, by what the clause of the node gives
(notes/concurrent/proofs-pools.md (P7), "A tree with nodes")

A thread node followed by `κ` is below the same node followed by `κ'`, if `κ r ≤ κ' r` at each
result `r` and each part that the clause of the node in safety gives (`Gives` of `Thread/TEq.lean`):
for a thread that may stop with a part of `Sp`, or, for a child of a `fork`, with a part of the
formula of the `fork`.

* `safeD_op_gives`: a thread node alone, other than `fork`, is safe for the results and the parts
  that its clause gives.
* `LeS.thr`: **(P4) at a thread node, in the form of `Gives`.**  It is `LeS.fork` at a `fork` and
  `LeS.node` at the other nodes.

This is the one place of (P7) that takes the thread nodes one by one.  It does not look at the
steps of a pool: those are in `LeS.fork` and in `LeS.node`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-- The results of a thread node and the parts that its clause gives them, for the thread itself,
when the names `D'` are known. -/
def givesPost (sem : Fml → Set (Part 𝔸 W Fml)) (G : Finset 𝔸) (p : Part 𝔸 W Fml)
    (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) :
    Finset 𝔸 → Set (ThrKind.Ret 𝔸 k × Part 𝔸 W Fml) :=
  fun D' => {e | ∃ G', G' ⊆ D' ∧ Gives sem G p k v e.1 .main G' e.2}

theorem givesPost_mono {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} (D₁ D₂ : Finset 𝔸)
    (h : D₁ ⊆ D₂) : givesPost (W := W) sem G p k v D₁ ⊆ givesPost sem G p k v D₂ :=
  fun _ ⟨G', hG', hg⟩ => ⟨G', hG'.trans h, hg⟩

end Pool

end SSA
