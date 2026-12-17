module

import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thms
import Silmaril.SSA.KrishnaswamiHereditaryLaws.Thms
import Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms

/-! A Silmaril client composing Neel Krishnaswami's typing, equation
and end theorems for his allocation/read/free example.
See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.HereditaryEndClient

open Nom SepAlg Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

noncomputable section

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev rules (_ : Bool) := Vff77e904.Ref.CRule.NoDetA1

private theorem allowed (b : Bool) : rules b .fixUnif → (poolEqRuns N).Unif :=
  fun h => absurd rfl h.2.2

/-- Krishnaswami's typing of the constant exit, here in total mode. -/
private theorem constantSeven :
    V60339516.Ref.CDerOn (specs N).lift (Vff77e904.SC.Std.eff N) (ax N) rules
      (.reg .tot lty7 exit7 (Designated.Ref.obsA (thr N) [] ⊤ ∅) Fx.one) := by
  unfold lty7 exit7 post7
  refine .conseq (by decide) .tot
    (.app (by decide) .tot (.stoup (by decide) .tot) _ (Fx.le_refl _)) ?_
  intro γ q h
  rw [subst_sat]
  refine ⟨q, emp, h, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

/-- The exit assertion describes the reported part, including its tokens. -/
theorem allocationOwned (v : Val N) (h : Heap N) (τ : Tok N (thr N).Fml) :
    (v, (h, τ)) ∈ exitPostT (post7 (𝔸 := N)) ↔ v = .num 7 ∧ h = emp ∧ τ = emp := by
  change (h ∈ (isNum (.var .z) 7).sat ((PUnit.unit, v) : (model N).env [.base .val]) ∧
    τ = emp ∧ Obs.none = Obs.none) ↔ _
  rw [mem_isNum, Designated.SC.Std.val_var_z]
  simp only [eq_self, and_true, and_assoc]

/-- Even with no caller frame the scheduler post admits every physical heap
at result 7. Membership alone says nothing about reachability. -/
theorem allocationPhysical (v : Val N) (w : Heap N) :
    (v, w) ∈ Machine.plus (exitPostT (post7 (𝔸 := N))) ↔ v = .num 7 := by
  constructor
  · rintro ⟨h, τ, hp, _⟩
    exact ((allocationOwned v h τ).mp hp).1
  · intro hv
    exact ⟨emp, emp, (allocationOwned v emp emp).mpr ⟨hv, rfl, rfl⟩,
      w, join_emp w⟩

/-- Either flag suffices for a framed total triple. The exit reports 7
and empty resources. The physical heap may contain a remainder. -/
theorem allocationTotal (b : Bool) :
    (model N).Mt.withSched.TripleTotal (run (St.init ((prog3 (𝔸 := N)).den .unit).forget))
      {emp} (Machine.plus (exitPostT post7)) := by
  have hv := SSA.SC.CEqRegRuns.totCl SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16
    (V60339516.SC.Std.CEq.sound_std allowed (j := .reg _ _ _ _) (V60339516.SC.Std.prog3_eq b))
    (SSA.SC.Std.CDerOn.totCl_std allowed (constantSeven (N := N)))
  apply SSA.SC.Std.scTotCl_run_tripleTotal_std hv
  rintro _ rfl
  exact ⟨rfl, rfl⟩

end
end SSA.HereditaryEndClient
