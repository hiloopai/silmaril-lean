module

public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.ActsLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ActsLoop.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The actions of a node and of a loop (lab-assertions-par.md 10.3 (f))

`Acts.node_intro`, `Acts.op`: the actions of `a ▹ κ`.  `Acts.dagger`: the actions of a loop are
those of its body.  `Thread.dagger`: so typed threads are closed under loops.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

section

variable {S : ActSig.{u}} {X Y : Type u}

theorem Acts.node_intro {𝒜 : S.Act → Prop} {a : S.Act} {κ : S.R a → Tree S.R X} (ha : 𝒜 a)
    (hκ : ∀ r, Acts 𝒜 (κ r)) : Acts 𝒜 (Tree.node a κ) :=
  Acts.proof_node_intro ha hκ

theorem Acts.op {𝒜 : S.Act → Prop} {a : S.Act} (ha : 𝒜 a) : Acts 𝒜 (Tree.op (R := S.R) a) :=
  Acts.node_intro ha fun r => Acts.ret 𝒜 r

/-- The actions of a loop are those of its body. -/
theorem Acts.dagger {𝒜 : S.Act → Prop} {c : X → Tree S.R (Y ⊕ X)} (hc : ∀ x, Acts 𝒜 (c x))
    (x : X) : Acts 𝒜 (Tree.dagger c x) :=
  Acts.proof_dagger hc x

end

section

open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The rule for loops, for typed threads: the body is a thread from each state of the
invariant, for the postcondition of the loop or the invariant again. -/
theorem Thread.dagger {𝒜 : S.Act → Prop} (hE : M.Equivariant) {c : X → Tree S.R (Y ⊕ X)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Set (Y × W)} {I : Set (X × W)}
    {sQ sQI : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Thread 𝒜 (c x) {h | (x, h) ∈ I} (sumPost Q I)) (x : X) :
    M.Thread 𝒜 (Tree.dagger c x) {h | (x, h) ∈ I} Q :=
  Thread.proof_dagger hE hcs hQ hQI hc x

end

end Machine

end SSA
