module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.StageErase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageErase.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]

theorem proof_curC_smul {V : RA.View 𝔸} {m : CMem 𝔸 Fam} (h : CurC V m) (π : FinPerm 𝔸) :
    CurC (π • V) (π • m) := by
  refine ⟨(over 𝔸).cur_smul h.1 π, fun l c e => ?_⟩
  have e' : (m.2.val (π⁻¹ l)).map (fun b => π • b) = some c := e
  obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 e'
  exact h.2 _ c₀ hc₀

theorem proof_curC_emp (V : RA.View 𝔸) : CurC V (emp : CMem 𝔸 Fam) :=
  ⟨(over 𝔸).cur_emp V, fun l c e => by
    have e' : (FMap.empty : FMap 𝔸 (ACell Fam)).val l = some c := e
    rw [FMap.val_empty] at e'
    cases e'⟩

theorem proof_curC_join {V : RA.View 𝔸} {p q m : CMem 𝔸 Fam} (h : Join p q m) :
    CurC V m ↔ CurC V p ∧ CurC V q := by
  have hc : Join p.2 q.2 m.2 := h.2
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hp, hq⟩ := ((over 𝔸).cur_join h.1).1 h1
    refine ⟨⟨hp, fun l c e => ?_⟩, hq, fun l c e => ?_⟩
    · rcases hy : q.2.val l with _ | y
      · exact h2 l c ((FMap.join_val_right_none hc hy).trans e)
      · obtain ⟨z, hz, ez⟩ := FMap.join_val_some hc e hy
        have := h2 l z ez
        rwa [← (ACell.cjoin_fam hz).2] at this
    · rcases hx : p.2.val l with _ | x
      · exact h2 l c ((FMap.join_val_left_none hc hx).trans e)
      · obtain ⟨z, hz, ez⟩ := FMap.join_val_some hc hx e
        have := h2 l z ez
        rwa [← (ACell.cjoin_fam (Cell.cjoin_comm hz)).2] at this
  · rintro ⟨⟨hp1, hp2⟩, hq1, hq2⟩
    refine ⟨((over 𝔸).cur_join h.1).2 ⟨hp1, hq1⟩, fun l c e => ?_⟩
    rcases hx : p.2.val l with _ | x
    · exact hq2 l c ((FMap.join_val_left_none hc hx).symm.trans e)
    · rcases hy : q.2.val l with _ | y
      · exact hp2 l c ((FMap.join_val_right_none hc hy).symm.trans e)
      · obtain ⟨z, hz, ez⟩ := FMap.join_val_some hc hx hy
        obtain rfl : z = c := Option.some.inj (ez.symm.trans e)
        rw [← (ACell.cjoin_fam hz).2]
        exact hp2 l x hx

end Atomic

end RAV

end SSA
