module

import Silmaril.SSA.KrishnaswamiTotalRoutine.Thms
import Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms

/-! Silmaril clients of Neel Krishnaswami's *ssa-v2*, total runs §10.7.
Use his standard allocation/read/free equation at either flag, and instantiate
his separation of the two total relations even at equal lock levels. -/

namespace SSA.TotalRoutineClient

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Ref (scTotBelow)
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev rules (_ : Bool) := Vff77e904.Ref.CRule.NoDetA1

private theorem uniform (b : Bool) : rules b .fixUnif → (poolEqRuns N).Unif :=
  fun h => absurd rfl h.2.2

/-- A total label typing, including the case of a nonempty context. -/
theorem stoup {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    (L : LTyR (thr N).parts Γ l) :
    (scTotBelow (thr N)).ValidLab L (CTm.stoup (ξ := ξ)) L :=
  SSA.SC.Std.CDerOn.sound_std_totBelow_lab uniform (.stoup (by decide) .tot)

/-- The direct exit establishes the precise postcondition for 7. -/
private theorem direct :
    V60339516.Ref.CDerOn (specs N).lift (Vff77e904.SC.Std.eff N) (ax N) rules
      (.reg .tot lty7 exit7 (Designated.Ref.obsA (thr N) [] ⊤ ∅) Fx.one) := by
  unfold exit7 lty7 post7
  refine .conseq (by decide) .tot
    (.app (by decide) .tot (.stoup (by decide) .tot) _ (Fx.le_refl _)) fun γ q hq => ?_
  rw [subst_sat]
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

/-- The equation uses the grade of `lty7`. R7 can use another grade in the
return stoup, since `ValidReg` here only inspects the return assertion. -/
theorem allocation (b : Bool) (φ : Fx) :
    (scTotBelow (thr N)).ValidReg
      (.arr _ ((Designated.Ref.obsA (thr N) [_] ⊤ ∅).star post7) φ)
      prog3 (Designated.Ref.obsA (thr N) [] ⊤ ∅) := by
  have hExit := SSA.SC.Std.CDerOn.sound_std_totBelow uniform (direct (N := N))
  exact SSA.SC.CEqRegRuns.totBelow SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 (L' := .arr _ ((Designated.Ref.obsA (thr N) [_] ⊤ ∅).star post7) φ)
    (V60339516.SC.Std.CEq.sound_std uniform (j := .reg _ _ _ _) (V60339516.SC.Std.prog3_eq b))
    hExit

/-- From the empty owned heap, R8 gives the framed total scheduler triple. -/
theorem returnsSeven (b : Bool) :
    (model N).Mt.withSched.TripleTotal (run (St.init ((prog3 (𝔸 := N)).den ()).forget))
      {emp} (Machine.plus (exitPostT (post7 (𝔸 := N)))) := by
  apply SSA.Ref.scTotBelow_run_tripleTotal SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 not_blocked (allocation b Fx.one)
  rintro _ rfl
  exact ⟨rfl, rfl⟩

noncomputable section

private abbrev M := (model ℕ).Mt
private abbrev F := (thr ℕ).Fml
local instance : SepAlg (Part ℕ (Heap ℕ) F) := NomSepAlg.toSepAlg ℕ
private abbrev code : Tree (thrSigF ℕ F (model ℕ).sig).R PUnit :=
  SSA.SC.Pool.ar2 1 2 (Tree.ret .unit)

/-- Equal levels already separate pointwise closure from threadwise safety. -/
theorem equalLevels :
    ∃ (D : Finset ℕ) (p : Part ℕ (Heap ℕ) F), supp p ⊆ D ∧
      (∀ m O, SSA.SC.Pool.TotBelow M (thr ℕ).sem (thr ℕ).lvl
        (fun _ _ => Set.univ) D code p m O) ∧
      ∀ Q Sp D' m O, ¬ M.SafeDTotRev True (thr ℕ).sem (thr ℕ).lvl Q Sp D' code p m O := by
  let R : F := ⟨.emp, 0⟩
  obtain ⟨p, _, h₁, h₂⟩ := SSA.SC.Pool.exists_two_cells
    (emp : Part ℕ (Heap ℕ) F) R R (by decide : 1 ≠ 2)
  let D : Finset ℕ := insert 1 (insert 2 (supp p))
  refine ⟨D, p, by intro a ha; simp [D, ha], ?_⟩
  exact SSA.SC.Pool.totBelow_ar2 (M := M) (x := PUnit.unit) (lvl := (thr ℕ).lvl)
    Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent (thr ℕ).sem_smul h₁ h₂ (by decide)
    rfl (fun _ h => h) rfl (fun _ h => h) (by simp [D]) (by simp [D])
    (fun π _ => Tree.smul_ret π _) (le_refl _)

end

end SSA.TotalRoutineClient
