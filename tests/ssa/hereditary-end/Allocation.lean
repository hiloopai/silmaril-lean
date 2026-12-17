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

/-- Either flag of the allocation equation suffices. The scheduler has
a framed total triple with the precise result post (7 and empty heap). -/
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
