module

public import Silmaril.SSA.Refinement.UniformSwap.Joined.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Thms

/-!
# Fork-free trees and feedback with joined children

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

/-- At every node, on every branch, exclude only the fork operation.
This is Krishnaswami's coinductive action predicate. -/
def ForkFree (w : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  Machine.Acts (S := thrSigF 𝔸 Fml S) (fun α => α.1 ≠ .inr .fork) w

/-- At arbitrarily late batch lengths the tree joins its children
before returning or stopping. The cut schedule can depend on the
initial input and part. Individual rounds may leave live children. -/
def JoinedBatches {P : Type u} (J : Set (X × P))
    (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) : Prop :=
  ∀ x p, (x, p) ∈ J → ∀ n : ℕ, ∃ m ≥ n, Joined ∅ (Tree.rounds c m x)

end SSA.Pool.UniformSwap
