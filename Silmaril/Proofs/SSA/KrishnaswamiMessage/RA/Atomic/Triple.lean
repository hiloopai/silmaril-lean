module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Triple.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

theorem proof_vstar_right_comm {A B C : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} :
    vstar (vstar A B) C V ⊆ vstar (vstar A C) B V := by
  rintro p ⟨ab, c, hj, ⟨a, b, hj', ha, hb⟩, hc⟩
  obtain ⟨bc, h1, h2⟩ := join_assoc hj' hj
  obtain ⟨ac, h3, h4⟩ := join_assoc' h2 (join_comm h1)
  exact ⟨ac, b, h4, ⟨a, c, h3, ha, hc⟩, hb⟩

theorem proof_vstar_precise {A B : VAssn 𝔸 Fam Fml} {V : RA.View 𝔸} {z p p' : APart 𝔸 Fam Fml}
    (hA : ∀ a a', a ∈ A V → a' ∈ A V → Sub a z → Sub a' z → a = a')
    (hB : ∀ b b', b ∈ B V → b' ∈ B V → Sub b z → Sub b' z → b = b')
    (hp : p ∈ vstar A B V) (hp' : p' ∈ vstar A B V) (hs : Sub p z) (hs' : Sub p' z) : p = p' := by
  obtain ⟨a, b, hj, ha, hb⟩ := hp
  obtain ⟨a', b', hj', ha', hb'⟩ := hp'
  obtain rfl := hA a a' ha ha' ((show Sub a p from ⟨b, join_comm hj⟩).trans hs)
    ((show Sub a' p' from ⟨b', join_comm hj'⟩).trans hs')
  obtain rfl := hB b b' hb hb' ((show Sub b p from ⟨a, hj⟩).trans hs)
    ((show Sub b' p' from ⟨a, hj'⟩).trans hs')
  exact join_func hj hj'

end Atomic

end RAV

end SSA
