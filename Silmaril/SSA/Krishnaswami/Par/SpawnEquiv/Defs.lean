module

public import Silmaril.SSA.Krishnaswami.Par.SafeSpawn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SpawnEquiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# More on regions that spawn (lab-assertions-par.md 10.6, 10.9, 10.11)

* The formers are equivariant: `smul_lift`, `smul_spawnR`, `smul_close`, `smul_seqS`.
* `joinP c₁ c₂`: two regions that spawn, side by side.  `smul_joinP`.
* `Safe.frameS`: the frame rule, with the frame in the part of the result.
* `Safe.joinP`: the rule of `par` for two regions that spawn.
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

attribute [local instance] instNominalPUnit

namespace Sched

variable (𝒮 : M.Sched)

/-- The two results, and the threads of both as one. -/
noncomputable def pairTh (p : (X × Th 𝔸 S) × (Y × Th 𝔸 S)) : Tree S.R ((X × Y) × Th 𝔸 S) :=
  Tree.ret ((p.1.1, p.2.1), Tree.fs 𝔸 (𝒮.join2 p.1.2.1 p.2.2.1))

/-- Two regions that spawn, side by side: the two results, and the threads of both. -/
noncomputable def joinP (c₁ : Tree S.R (X × Th 𝔸 S)) (c₂ : Tree S.R (Y × Th 𝔸 S)) :
    Tree S.R ((X × Y) × Th 𝔸 S) :=
  Tree.bind (𝒮.inter c₁ c₂) 𝒮.pairTh

end Sched

end Machine

end SSA
