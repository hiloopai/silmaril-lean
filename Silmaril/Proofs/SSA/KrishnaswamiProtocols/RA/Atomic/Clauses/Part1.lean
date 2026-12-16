module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

private theorem join_xchg {L : Type} [SepAlg L] {a f af b w : L} (h1 : Join a f af)
    (h2 : Join af b w) : ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

@[expose]
def Protocols.proof_allocAtCl : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml (.inr .allocAt) where
  holds := Protocols.allocAtHolds (𝔸 := 𝔸) semR app
  mono := by
    intro v D V p K K' hK h l hl t ht
    obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h l hl t ht
    exact ⟨Q, hP, pQ, p₀, hj, h1, fun p' hp' => hK _ _ _ _ (h2 p' hp')⟩
  grow := by
    intro v D V p K h l hl t ht
    obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h l hl t ht
    exact ⟨Q, hP, pQ, p₀, hj, h1, fun p' hp' =>
      ⟨Finset.subset_union_left.trans (Finset.subset_insert l _), h2 p' hp'⟩⟩
  weaken := by
    intro v D D₂ V p K hD h l hl t ht
    obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h l (fun h' => hl (hD h')) t ht
    exact ⟨Q, hP, pQ, p₀, hj, h1, fun p' hp' =>
      ⟨insert l (D ∪ supp Q), Finset.insert_subset_insert l (Finset.union_subset_union_left hD),
        h2 p' hp'⟩⟩
  frame := by
    intro v D V p f pf K hjf h l hl t ht
    obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h l hl t ht
    obtain ⟨p₀f, h3, h4⟩ := join_assoc hj hjf
    refine ⟨Q, hP, pQ, p₀f, h4, h1, fun p' hp' => ?_⟩
    obtain ⟨p'', h5, h6⟩ := join_xchg h3 hp'
    exact ⟨p'', h6, h2 p'' h5⟩
  above := by
    intro v D V p K hV h l hl t ht
    obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h l hl t ht
    refine ⟨Q, hP, pQ, p₀, hj, h1, fun p' hp' => ⟨RA.View.le_set ?_, h2 p' hp'⟩⟩
    rw [RA.View.ts_eq_zero fun h' => hl (hV h')]
    exact Nat.zero_le t

end Atomic

end RAV

end SSA
