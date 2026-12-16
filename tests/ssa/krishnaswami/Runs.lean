module

import Silmaril.SSA.KrishnaswamiRuns.SC.Thms

/-! Silmaril clients of Neel Krishnaswami’s N5 and N7 at `5f29657e`. -/

open SSA Nom SepAlg
open scoped ProdAlg

namespace SSA.Std

-- N5 works on a real allocated cell and knows only its name.
example (l : ℕ) :
    SC.Pool.ValidRuns (modelD16 ℕ).Mt (thrD16 ℕ).sem (n5Post l) (fun _ => ∅) {l}
      (n5 l) (statePart (Heap.single l (Val.num 0))) ∧
    ¬ (modelD16 ℕ).Mt.SafeDRev (thrD16 ℕ).sem (n5Post l) (fun _ => ∅) {l}
      (n5 l) (statePart (Heap.single l (Val.num 0))) :=
  ⟨SC.Std.n5_validRuns (Finset.mem_singleton_self l), SC.Std.n5_not_safeD l {l}⟩

-- Transport a fixed post across the pool order. Neither tree gets past join.
example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (D : Finset 𝔸) :
    SC.Pool.ValidRuns (modelD16 𝔸).Mt (thrD16 𝔸).sem n7Post (fun _ => ∅) D
      (n7 (Val.num 1)) emp ∧
    ¬ (modelD16 𝔸).Mt.SafeDRev (thrD16 𝔸).sem n7Post (fun _ => ∅) D (n7 (Val.num 1)) emp :=
  ⟨SC.Pool.LeS.validRuns Heap.w1 (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ _ _ h => h)
    (SC.Std.n7_equivS D).1
    ((SC.Std.n7_zero_safeD D).validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)),
   SC.Std.n7_not_safeD D⟩

end SSA.Std
