module

import Silmaril.SSA.KrishnaswamiLocalEnds.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
import Silmaril.SSA.KrishnaswamiHereditaryEnd.Std.TotClEnd.Thms

/-!
Silmaril clients of [**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md)'s
fitting-start theorem and stronger standard soundness at `f103e7f4`.
The allocation equation and impossible lock invariant are his examples.
-/

namespace SSA.LocalEndsClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Std (equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped ProdAlg

noncomputable section

private abbrev rules (_ : Bool) := Vff77e904.Ref.CRule.NoDetA1
private theorem uniform (b : Bool) : rules b .fixUnif → (poolEqRuns ℕ).Unif :=
  fun h => absurd rfl h.2.2

/-- The derivation can invoke the law schema at either flag. -/
theorem lawsEnabled (b : Bool) : rules b .law := by
  change Vff77e904.Ref.CRule.NoDetA1 .law
  decide

private abbrev R := Part ℕ (Heap ℕ) (thr ℕ).Fml
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private abbrev entry := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅

private theorem seven :
    Va743ddf4.Ref.CDerOn (specs ℕ).lift (Vff77e904.SC.Std.eff ℕ) (ax ℕ) rules
      (.reg .tot lty7 exit7 entry Fx.one) := by
  unfold exit7 lty7 post7
  refine Va743ddf4.Ref.CDerOn.exit (fun _ h => h.1) .tot _ (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

/-- Interpret the allocation and read laws and the typing of the constant exit
in the same hereditary induction. No premise about local termination is supplied. -/
theorem allocation (b : Bool) : (SSA.Ref.scTotCl (thr ℕ)).ValidReg lty7 prog3 entry :=
  SSA.SC.CEqRegRuns.totCl equivariantD16 noInventD16 Heap.w1 localActD16
    (Vf103e7f4.SC.Std.CDerOn.sound_std_totCl uniform (Va743ddf4.SC.Std.prog3_eq b))
    (Vf103e7f4.SC.Std.CDerOn.regT_std_totCl uniform seven).1

/-- From the empty heap the exit reports 7 and empty owned resources.
`Machine.plus` permits a remainder on the physical heap. -/
theorem scheduled (b : Bool) :
    (model ℕ).Mt.withSched.TripleTotal (run (St.init ((prog3 (𝔸 := ℕ)).den .unit).forget))
      {emp} (Machine.plus (exitPostT post7)) := by
  refine SSA.SC.Std.scTotCl_run_tripleTotal_std (allocation b) ?_
  rintro _ rfl
  exact ⟨rfl, rfl⟩

private abbrev bound := supp (𝔸 := ℕ) (PUnit.unit : (model ℕ).env []) ∪ supp (emp : R)

/-- A concrete fitting, satisfying part. The local law extracts an original triple
with existential posts. The scheduler above uses the framed exit post. -/
theorem localTriple (b : Bool) :
    ∃ lvl Q Sp m O, (model ℕ).Mt.SafeDTotRev True (thr ℕ).sem lvl Q Sp bound
      ((prog3 (𝔸 := ℕ)).den .unit) (emp : R) m O := by
  have h := Vf103e7f4.Ref.scTotCl_local_endsS equivariantD16 noInventD16 Heap.w1
    localActD16 not_blocked (d := prog3 (𝔸 := ℕ)) (by simp [prog3, readFree, freeExitV, CTm.Local])
    (allocation b)
  exact h .unit (emp, Obs.obs ⊤ ∅) ⟨rfl, rfl⟩ bound
    Finset.subset_union_left Finset.subset_union_right (V54a6cc9d.SC.Pool.hasStart_emp _ _ _ _ emp)

private abbrev bad : R :=
  cell (Heap ℕ) 1 (LCell.full false ⟨.star (.pt 2 (.num 7)) (.pt 2 (.num 7)), 0⟩)

private abbrev names := supp bad ∪ supp (𝔸 := ℕ) PUnit.unit
private abbrev bottom : Tree (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).R PUnit := ⊥

/-- The reservation covers the whole part and the return witness. Bottom is local,
but even with these known names there is no original total triple. -/
theorem noStart :
    supp bad ⊆ names ∧ Machine.Acts ((model ℕ).Mt.LocalNode (thr ℕ).Fml) bottom ∧
    ¬ Pool.HasStart (model ℕ).sig PUnit (thr ℕ).sem names bad ∧
    SSA.SC.Pool.TotCl (model ℕ).Mt (thr ℕ).sem (thr ℕ).lvl (fun _ _ => Set.univ)
      (fun _ _ => ∅) names bottom bad ⊤ ∅ ∧
    ∀ lvl Q Sp m O, ¬ (model ℕ).Mt.SafeDTotRev True (thr ℕ).sem lvl Q Sp names bottom bad m O :=
  ⟨Finset.subset_union_left, Machine.Acts.bot _,
    Vf103e7f4.SC.Std.not_hasStart_std 1 2 (.num 7) 0 names,
    Vf103e7f4.SC.Std.totCl_bot_no_start_std 1 2 (.num 7) 0 PUnit.unit
      Finset.subset_union_right (thr ℕ).lvl ⊤ ∅⟩

end
end SSA.LocalEndsClient
