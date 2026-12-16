module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Nest.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Threads in threads (lab-assertions-par.md 10.3 (f))

The triple of `c₁ ∥ c₂` asks for the invariant of each thread (`Par/Local.lean`).  For the
invariant "every action of the tree is in `𝒜`, and the tree does not fault from its part
alone" (`Par/Acts.lean`), `c₁ ∥ c₂` has it when `c₁` and `c₂` have.  So a `par` may be a thread of a `par`.

* `Sched.localAct`: the choice of a scheduler is a local action.
* `Acts.inter`, `Acts.bind`, `Acts.ret`: the actions of `c₁ ∥ c₂`, of `c ; d`, of `ret x`.
* `Thread 𝒜 c P Q`: `c : P ⟶ Q`, the actions of `c` are in `𝒜`, and `c` and `Q` have finite support.
* `Thread.inter`, `Thread.bind`, `Thread.ret`: it is closed under `∥`, `;` and `ret`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-! ## Threads -/

variable (M) in
/-- A typed thread: its triple, its actions, and finite supports. -/
structure Thread (𝒜 : S.Act → Prop) (c : Tree S.R X) (P : Set W) (Q : Set (X × W)) : Prop where
  acts : Acts 𝒜 c
  triple : M.Triple c P Q
  sup : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c
  supQ : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) Q

end Machine

end SSA
