module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Std.HeapAlongSteps.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlongSteps.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem supp_ptAnyF (l : 𝔸) : supp (𝔸 := 𝔸) (ptAnyF l) ⊆ {l} :=
  proof_supp_ptAnyF l

theorem step_exhale_ptAny_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (exhaleA .unit (ptAnyF l))) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.erase l :=
  proof_step_exhale_ptAny_iff

end Std

end SSA
