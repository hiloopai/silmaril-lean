module

public import Silmaril.SSA.ExecutionComparison.Names.Thms

@[expose] public section

namespace SSA.ExecutionComparison.Approximation

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Count successful steps before an exit or before reaching an action
satisfying P (for example a faulting or blocked action). Here none is
the latter event. A silent bottom has no finite witness. -/
inductive Finite (M : Machine 𝔸 S W) (P : S.Act → W → Prop) :
    Tree S.R X → W → ℕ → Option (Res 𝔸 (X × W)) → Prop
  | ret x w : Finite M P (Tree.ret x) w 0 (some (Res.mk ∅ (x,w)))
  | halt a κ w : P a w → Finite M P (Tree.node a κ) w 0 none
  | step {c d w v B n o} : M.Step c w B d v → Finite M P d v n o →
      Finite M P c w (n+1) (o.map (Res.nu B))

end SSA.ExecutionComparison.Approximation
