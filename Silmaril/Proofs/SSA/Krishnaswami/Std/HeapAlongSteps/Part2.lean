module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlongSteps.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supp_ptAnyF (l : 𝔸) : supp (𝔸 := 𝔸) (ptAnyF l) ⊆ {l} :=
  supp_subset fun π hπ => by
    ext a : 2
    rw [Fam.smul_sat]
    exact smul_ptAny_set (hπ l (Finset.mem_singleton_self l))

theorem proof_step_exhale_ptAny_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (exhaleA .unit (ptAnyF l))) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.erase l := by
  constructor
  · intro hs
    obtain ⟨p, ⟨v, rfl⟩, hj, hB⟩ :=
      Machine.exhale_step_state Heap.w1 (ptAnyF_determinate l) hs
    obtain ⟨e, -, -, hw'⟩ := of_join_single hj
    exact ⟨Heap.mem_dom_of_eq_some e, hB, hw'⟩
  · rintro ⟨hl, rfl, rfl⟩
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 ((w.hdom l).1 hl)
    exact Machine.step_exhale_of Heap.w1 (ptAnyF_determinate l) (join_erase_single e) ⟨v, rfl⟩

end Std

end SSA
