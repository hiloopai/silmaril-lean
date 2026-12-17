module

import Silmaril.SSA.NativeRATotal.Thms
import Silmaril.SSA.TotalClosureBounds.Examples.Thms
import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Thms
import Silmaril.SSA.Refinement.ClosedOver.Thms

/-! Neel Krishnaswami's G1 fork/join on the standard history heap.
The native total triple and the positive exit at the stronger post
use the independent §10.8 API. -/

namespace SSA.NativeRATotal.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.TotalInvariant Nom SepAlg
open scoped ProdAlg

private noncomputable abbrev R : RAV.Over (model ℕ).Mt (RAV.Mem ℕ) := RAV.overT ℕ
local instance : SepAlg (Tok ℕ T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

/-- The two closures hold at the strengthened post. The author’s
original total relation fails at that same post. -/
theorem closures : (raTotBelow R T).ValidReg target parallel start ∧
    (raTotCl R T).ValidReg target parallel start ∧ ¬ (raTot R T).ValidReg target parallel start := by
  have good := (pointwise_region_iff R).2 strengthened_below
  exact ⟨good, fun γ => pointwise_hereditary R (good γ),
    fun ht => not_total ((raTot_validReg_sc R).1 ht)⟩

private theorem clear {l : ℕ} {q : LPart ℕ (Heap ℕ) T.Fml} (h : q ∈ target.at (.unit, l) ()) :
    q.2 = Obs.obs ⊤ ∅ := by
  rw [target, LTyR.at_seq, LTyR.at_star, LTyR.at_and] at h
  obtain ⟨u, _, ⟨widePost, _⟩, rfl, frame⟩ := h
  rw [join_func frame (join_emp u)]
  obtain ⟨a, b, wa, tok, j⟩ := widePost
  have pair := j.2
  rw [wa.2, tok.2] at pair
  exact join_func pair (join_comm (Obs.join_none_right _))

/-- Current on just the zero cell, with any compatible frame. -/
theorem total_cell (l : ℕ) :
    RAV.RPoolTripleTotalV R.MR (St.init (parallel.den (.unit, l)).forget)
      (R.upPre {Heap.single l (.num 0)})
      (RAV.plusR (R.upQ (fun _ => {y | y.2 = RunEffects.TotalInvariant.cell l 0}) ∅)) := by
  apply total_at R not_blocked (closures.2.1 (.unit, l)) (Obs.allows_self _ _)
  · rintro _ rfl
    exact admits l
  · rintro O ⟨x, p⟩ ⟨h, _⟩
    cases x
    exact ⟨exact_cell h, (Obs.obs.inj (clear h)).2⟩

/-- A scheduled return fresh for any specified names, with the
original frame and a current zero cell at the end. -/
theorem framed_exit (l : ℕ) {p g m : RAV.Mem ℕ} {V : RA.View ℕ}
    (zero : R.erase p = Heap.single l (.num 0)) (cur : R.Cur V p) (hj : Join p g m) (F : Finset ℕ) :
    ∃ B U n a b, RAV.RPoolExitsV R.MR (St.init (parallel.den (.unit, l)).forget, RAV.Views.init V)
      m B () U n ∧ Disjoint B F ∧ Join b g n ∧ Sub a b ∧ V ≤ U ∧ R.Cur U a ∧
      R.erase a = Heap.single l (.num 0) := by
  obtain ⟨_, _, _, _, run⟩ := exists_exit R (total_cell l) ⟨zero, cur⟩ hj
  have input : ((R.erase p, emp), Obs.obs ⊤ ∅) ∈ start.sat (.unit, l) := by
    rw [zero]
    exact admits l
  have v := SSA.Ref.scTotBelow_validAt_runs (strengthened_below (.unit, l)) _ input _
    Finset.subset_union_left Finset.subset_union_right
  obtain ⟨_, B, x, U, n, _, a, _, b, _, _, fresh, hx, keep, part, inc, current, _, _, post⟩ :=
    Refinement.ClosedOver.exits_frame v hj cur run F
  cases x
  exact ⟨B, U, n, a, b, hx, fresh, keep, Sub.of_join_left part, inc, current,
    congrArg (fun q : Part ℕ (Heap ℕ) T.Fml => q.1) (exact_cell post)⟩

/-- The canonical lift supplies a concrete input and an actual exit.
All schedules from this input avoid fault, divergence and deadlock. -/
theorem initialized (l : ℕ) :
    let w := Heap.single l (Val.num 0)
    let c := (St.init (parallel.den (.unit, l)).forget, RAV.Views.init (R.vlift w))
    let m := R.lift w
    ¬ RAV.RPoolFaults R.MR c m ∧ ¬ RAV.RPoolDiverges R.MR c m ∧ ¬ RAV.RPoolDeadlocks9BA R.MR c m ∧
      ∃ B V n, RAV.RPoolExitsV R.MR c m B () V n := by
  intro w c m
  have input : (R.vlift w, m) ∈ R.upPre {w} := ⟨R.erase_lift w, R.cur_lift w⟩
  have ht := total_cell l
  have safe := (ht.1 _ _ _ _ input (join_emp m)).1
  obtain ⟨div, dead⟩ := ht.2 _ _ _ _ input (join_emp m)
  obtain ⟨B, x, V, n, hx⟩ := exists_exit R ht input (join_emp m)
  cases x
  exact ⟨safe, div, dead, B, V, n, hx⟩

end SSA.NativeRATotal.Example
