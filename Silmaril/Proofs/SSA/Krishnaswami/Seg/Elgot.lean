module

public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Elgot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe a u v w

namespace SSA

open Nom

section FsFun

variable {𝔸 : Type a} {X Y Z : Type*}

theorem FsFun.proof_comp [DecidableEq 𝔸] [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]
    {u : Y → Z} {t : X → Y} (hu : FsFun 𝔸 u) (ht : FsFun 𝔸 t) : FsFun 𝔸 (fun x => u (t x)) := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨s', hs'⟩ := ht
  refine ⟨s ∪ s', fun π hπ x => ?_⟩
  rw [hs π (fun a ha => hπ a (Finset.mem_union_left _ ha)),
    hs' π (fun a ha => hπ a (Finset.mem_union_right _ ha))]

theorem FsFun.proof_prodMk [DecidableEq 𝔸] [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]
    {u : X → Y} {t : X → Z} (hu : FsFun 𝔸 u) (ht : FsFun 𝔸 t) :
    FsFun 𝔸 (fun x => (u x, t x)) := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨s', hs'⟩ := ht
  refine ⟨s ∪ s', fun π hπ x => ?_⟩
  exact Prod.ext (hs π (fun a ha => hπ a (Finset.mem_union_left _ ha)) x)
    (hs' π (fun a ha => hπ a (Finset.mem_union_right _ ha)) x)

end FsFun

end SSA
