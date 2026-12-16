module

import Silmaril.SSA.KrishnaswamiPoolLaws.SC.Thms

/-! Use Neel Krishnaswami’s frame rule on N5, which fails safety for this post. -/

open SSA Nom SepAlg
open scoped ProdAlg

namespace SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

example {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D)
    {f pf : Part 𝔸 (Heap 𝔸) (Fml 𝔸)}
    (hj : Join (statePart (Heap.single l (Val.num 0))) f pf) :
    SC.Pool.ValidRuns (modelD16 𝔸).Mt (thrD16 𝔸).sem
      (Machine.framePostD (n5Post l) f) (fun _ => ∅) D (n5 l) pf :=
  SC.Pool.ValidRuns.frame Heap.w1 (thrD16 𝔸).sem_smul (SC.Std.n5_validRuns hl) hj

end SSA.Std
