module

import Silmaril.SSA.KrishnaswamiPEKnown.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms

/-! Independent controls for Neel Krishnaswami's quiet-move counterexample.
The script still permits the renamed move when the system can no longer take it. -/

namespace SSA.Veacde6ef.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

private abbrev I := Designated.SC.Std.model ℕ
private abbrev History := SHist ℕ (Heap ℕ) (Std.Fml ℕ) Unit
private abbrev emptyPart := optTok (Heap ℕ) 0 (none : Option (Std.Fml ℕ))
private def start : History := ⟨emptyPart, []⟩
private def rec1 : SRec ℕ (Heap ℕ) (Std.Fml ℕ) Unit := ⟨{1}, .quiet, false, emptyPart⟩
private def script : Set History := {start, start.snoc rec1}
private def σ : Cfg ℕ I.sig (Heap ℕ) (Std.Fml ℕ) Unit :=
  Cfg.one Tbl.nil 0 ⊥ emptyPart none
private def π := FinPerm.swap (1 : ℕ) 2

private theorem allowed :
    SSA.SC.Pool.Script.Mv ∅ script start {1} {1} .quiet false (start.snoc rec1) :=
  ⟨rec1, rfl, rfl, Finset.Subset.refl _, rfl, rfl, 1, fun _ _ => rfl, _, Or.inr rfl,
    (one_smul _ _).symm⟩

/-- From just the thread id, the system can make 1. -/
theorem freshMove :
    (sys I.Mt Std.Fml.sem (Env.script ∅ script)).move
      ({0}, σ, start) false ({0} ∪ {1} ∪ ∅, σ, start.snoc rec1) := by
  have fit : FitsAt Std.Fml.sem σ start.part
      ((emp, (optTok (Heap ℕ) 0 (none : Option (Std.Fml ℕ))).2) : Part ℕ (Heap ℕ) (Std.Fml ℕ)) :=
    fitsAt_one (sem := Std.Fml.sem) (S := I.sig) (X := Unit) (t := 0) (c := ⊥)
      (o := none) (join_emp emp)
  have h := EMove.mk (part := SHist.part)
    (mv := fun q B N l q' => SSA.SC.Pool.Script.Mv ∅ script q B N l false q')
    (D := {0}) (σ := σ) (σ' := σ) (q := start) (q' := start.snoc rec1)
    fit allowed (Move.quiet rfl) ⟨_, fit⟩ (by simp [NomSepAlg.supp_emp])
  rw [NomSepAlg.supp_emp] at h
  exact h

/-- Conjugation preserves the permission to append the swapped record. -/
theorem renamedMove :
    SSA.SC.Pool.Script.Mv (∅ : Finset ℕ) (π • script) (π • start) {2} {2}
      (π • MvLbl.quiet) false (π • start.snoc rec1) := by
  have h := Script.Mv.conj allowed π
  have e : ({1} : Finset ℕ).map π.toEmbedding = {2} := by
    rw [Finset.map_singleton]
    exact congrArg (fun a : ℕ => ({a} : Finset ℕ)) (FinPerm.swap_apply_left _ _)
  rwa [Finset.map_empty, e] at h

/-- Reserving 2 at the renamed start excludes every path to the swapped history. -/
theorem reserved (D : Finset ℕ) (σ' : Cfg ℕ I.sig (Heap ℕ) (Std.Fml ℕ) Unit) :
    ¬ (sys I.Mt Std.Fml.sem (Env.script ∅ (π • script))).Reach
      ({0, 2}, σ, π • start) (D, σ', π • start.snoc rec1) := by
  intro h
  obtain ⟨_, L, hist, fresh⟩ := Script.reach_recs h
  have e : L = [π • rec1] := by
    simpa [SHist.smul_def, SHist.snoc, start] using hist.symm
  have hd := fresh (π • rec1) (by simp [e])
  have made : 2 ∈ (π • rec1).made := by
    show 2 ∈ ({1} : Finset ℕ).map π.toEmbedding
    rw [Finset.map_singleton]
    exact Finset.mem_singleton.mpr (FinPerm.swap_apply_left _ _).symm
  exact Finset.disjoint_left.mp hd made (by simp)

end
end SSA.Veacde6ef.SC.Pool.Examples
