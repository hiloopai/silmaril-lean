module

import Silmaril.SSA.KrishnaswamiPEProved.Thms
import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms

/-! Independent clients of Neel Krishnaswami’s partial equivariance results at 2d0080c6.
See `docs/ssa/ssa-v2/krishnaswami-pe-proved.md` and `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.V2d0080c6.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

noncomputable section

private abbrev M := (Designated.SC.Std.model ℕ).Mt

/-- All nine model hypotheses hold for the standard SC machine with heap domains as ownership. -/
theorem heapHyp : PEHyp M Std.Fml.sem Heap.dom where
  w1 := Heap.w1
  loc := Designated.Ref.Model.mt_localAct Std.localActD16 Heap.w1
  pers := Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1
  equiv := Designated.Ref.Model.mt_equivariant Std.equivariantD16
  noInv := Designated.Ref.Model.mt_noInvent Std.noInventD16 Heap.w1
  semEq π φ p hp := Std.Body.sem_smul π φ.body p hp
  valSwap := Std.heap_valSwap
  ownApart _ _ _ h := h.1
  ownSupp := Heap.dom_subset_supp

/-- On the same model and result type, the new obligation holds and the original fails. -/
theorem heapSeparation :
    PEOkKn (X := Unit) M Std.Fml.sem Heap.dom ∧ ¬ PEOk (X := Unit) M Std.Fml.sem Heap.dom :=
  ⟨peOkKn, peOk_false heapHyp⟩

/-- The stop specification is arbitrary. There is no extra equivariance premise. -/
theorem heapReceipt (Sp : Finset ℕ → Set (Part ℕ (Heap ℕ) (Std.Fml ℕ))) :
    GivenTakenOk (X := Unit) M Std.Fml.sem Sp Heap.dom :=
  givenTakenOk

/- Krishnaswami's quiet-move construction with a known name 1, fresh swap partner 2
and a third name 3 made by the observer. -/

private abbrev I := Designated.SC.Std.model ℕ
private abbrev H := SHist ℕ (Heap ℕ) (Std.Fml ℕ) Unit
private abbrev e := optTok (Heap ℕ) 0 (none : Option (Std.Fml ℕ))
private def q : H := ⟨e, []⟩
private def r : SRec ℕ (Heap ℕ) (Std.Fml ℕ) Unit := ⟨{3}, .quiet, false, e⟩
private def histories : Set H := {q, q.snoc r}
private def σ : Cfg ℕ I.sig (Heap ℕ) (Std.Fml ℕ) Unit := Cfg.one Tbl.nil 0 ⊥ e none
private def π := FinPerm.swap (1 : ℕ) 2
private abbrev D : Finset ℕ := {0, 1}
private abbrev L := Env.script (∅ : Finset ℕ) histories

private theorem fixed (ρ : FinPerm ℕ) : ρ • e = e := by
  exact NomSepAlg.smul_emp ρ

private theorem ok : Script.Ok (∅ : Finset ℕ) histories := by
  have last : ∀ (x : H) y, x.snoc y ∈ histories → y = r := by
    intro x y hx
    rcases hx with eq | eq
    · exact absurd (congrArg (fun h : H => h.recs.length) eq) (by simp [q, SHist.snoc])
    · exact (SHist.snoc_inj eq).2
  refine ⟨fun x y hy => ?_, fun x y hy s _ _ => ?_⟩
  · rw [last x y hy]
    exact Finset.empty_subset _
  · rw [last x y hy]
    intro ρ hρ
    have h : ρ 3 = 3 := hρ 3 (by simp [r])
    rw [SRec.smul_def]
    simp only [r, fixed, Finset.map_singleton]
    change SRec.mk {ρ 3} .quiet false e = SRec.mk {3} .quiet false e
    rw [h]

private theorem ready : Start L D Tbl.nil 0 e none q := by
  refine ⟨(Env.script_named ok).mono (Finset.empty_subset _), by simp [D], Tbl.supports_nil,
    ?_, by simp, fun ρ _ => ?_⟩
  · have h : supp (𝔸 := ℕ) e = ∅ := NomSepAlg.supp_emp
    rw [h]
    exact Finset.empty_subset _
  · change (⟨ρ • e, []⟩ : H) = q
    rw [fixed]
    rfl

private theorem cuts :
    (sdCut M Std.Fml.sem L π).move ((D, σ, q), ∅, ∅) false
      ((D ∪ {3} ∪ ∅, σ, q.snoc r), ∅, ∅) := by
  have fit : FitsAt Std.Fml.sem σ q.part
      ((emp, e.2) : Part ℕ (Heap ℕ) (Std.Fml ℕ)) :=
    fitsAt_one (sem := Std.Fml.sem) (S := I.sig) (X := Unit) (t := 0) (c := ⊥)
      (o := none) (join_emp emp)
  have allowed : SSA.SC.Pool.Script.Mv ∅ histories q {3} {3} .quiet false (q.snoc r) :=
    ⟨r, rfl, rfl, Finset.Subset.refl _, rfl, rfl, 1, fun _ _ => rfl, _, Or.inr rfl,
      (one_smul _ _).symm⟩
  have mv := EMove.mk (part := SHist.part)
    (mv := fun x B N l y => SSA.SC.Pool.Script.Mv ∅ histories x B N l false y)
    (D := D) (σ := σ) (σ' := σ) (q := q) (q' := q.snoc r)
    fit allowed (Move.quiet rfl) ⟨_, fit⟩ (by simp [D, NomSepAlg.supp_emp])
  rw [NomSepAlg.supp_emp] at mv
  refine ⟨⟨mv, by simp, by simp⟩, by simp, by simp, ?_⟩
  intro t x p ho _
  change none = some (x, p) at ho
  cases ho

/-- The repaired simulation reaches a history with an appended record. -/
theorem renamedRun :
    ∃ B : Finset ℕ,
      (sys M Std.Fml.sem (Env.script (∅ : Finset ℕ) (π • histories))).Reach
        (D ∪ {2}, Cfg.one (π • Tbl.nil) 0 ⊥ e none, π • q)
        (B, mixCfg π ∅ ∅ σ, π • q.snoc r) ∧ B ⊆ (D ∪ {3}) ∪ {2} := by
  have safe : ∀ v, (sdCut M Std.Fml.sem L π).Reach ((D, σ, q), ∅, ∅) v →
      SSA.V710257e1.SC.Pool.SafeActs M v.1.2.1 := by
    intro v hv t k a κ p ht
    rw [sdCut_reach_bot hv] at ht
    by_cases h : t = 0
    · subst t
      rw [FMap.val_single_self] at ht
      exact (Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj ht))).elim
    · rw [FMap.val_single_of_ne h] at ht
      cases ht
  have run : (sdCut M Std.Fml.sem L π).Reach ((D, σ, q), ∅, ∅)
      ((D ∪ {3} ∪ ∅, σ, q.snoc r), ∅, ∅) := Relation.ReflTransGen.single
    (Or.inr ⟨false, cuts⟩)
  obtain ⟨B, reach, bound, _, _⟩ := pe_run (u := 1) (u' := 2) (c := ⊥) heapHyp ready
    (by simp [D]) (fun ρ _ => Tree.smul_bot ρ) (fixed π)
    (FinPerm.swap_apply_of_ne_of_ne (by decide) (by decide)) rfl safe run (by simp [D])
  exact ⟨B, reach, by simpa only [Finset.union_empty] using bound⟩

end
end SSA.V2d0080c6.SC.Pool.Examples
