module

public import Silmaril.SSA.ExecutionComparison.Defs

@[expose] public section

namespace SSA.ExecutionComparison.Names

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A finite or infinite run can be indexed by ℕ, ignoring the suffix after
the last transition. Store the binder with the departing configuration. -/
structure Run (𝔸 : Type*) (S : ActSig.{u}) (X W : Type u) where
  tree : ℕ → Tree S.R X
  state : ℕ → W
  bound : ℕ → Finset 𝔸

namespace Run

variable (r : Run 𝔸 S X W)

def step (M : Machine 𝔸 S W) (i : ℕ) : Prop :=
  M.Step (r.tree i) (r.state i) (r.bound i) (r.tree (i+1)) (r.state (i+1))

/-- Prior steps, most recent first. The policy can also see the current
tree and state before specifying which names to avoid. -/
def history : ℕ → List (Tree S.R X × W × Finset 𝔸)
  | 0 => []
  | i+1 => (r.tree i, r.state i, r.bound i) :: history i

/-- Close a suffix outcome under the binders of n preceding steps. -/
noncomputable def close (i : ℕ) : ℕ → Res 𝔸 (X × W) → Res 𝔸 (X × W)
  | 0, o => o
  | n+1, o => Res.nu (r.bound i) (close (i+1) n o)

end Run

end SSA.ExecutionComparison.Names
