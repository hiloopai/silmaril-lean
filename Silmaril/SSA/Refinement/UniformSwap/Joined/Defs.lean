module

public import Silmaril.SSA.Refinement.UniformSwap.Checkpoint.Defs

/-!
# Joined forks at every finite depth

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml X Y : Type u}

/-- Direct children still to join along this branch. A child starts
its own set. Detaching a child does not discharge a join. -/
def pending (B : Finset 𝔸) (α : (thrSigF 𝔸 Fml S).Act) : (thrSigF 𝔸 Fml S).R α → Finset 𝔸 :=
  match α with
  | ⟨.inr .fork, _⟩ => Sum.elim (fun i => insert i B) (fun _ => ∅)
  | ⟨.inr .join, i⟩ => fun _ => B.erase i
  | _ => fun _ => B

/-- Check to depth `n` that each branch joins its direct children
before a return or a stop. Examine all possible replies. -/
def JoinedAt : ℕ → Finset 𝔸 → Tree (thrSigF 𝔸 Fml S).R X → Prop
  | 0, _, _ => True
  | n + 1, B, w =>
    (∀ x, w = Tree.ret x → B = ∅) ∧
    (∀ α κ, w = Tree.node α κ → (α.1 = .inr .stop → B = ∅) ∧
      ∀ r, JoinedAt n (pending B α r) (κ r))

/-- A path condition on the tree alone. Divergence is permitted. -/
def Joined (B : Finset 𝔸) (w : Tree (thrSigF 𝔸 Fml S).R X) : Prop := ∀ n, JoinedAt n B w

end SSA.Pool.UniformSwap
