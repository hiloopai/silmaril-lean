module

public import Silmaril.SSA.Refinement.ReadBeforeJoin.Defs
import Silmaril.SSA.Refinement.LocalOutcomes.Compatibility.Thms

/-!
# Reading before join violates SC run validity

Independent test of Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ra/later.md`
§8 at `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
-/

public section
namespace SSA.Refinement.ReadBeforeJoin.Proofs

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {l t : A} {D : Finset A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "E" => Pool.Env.still PUnit (emp : Resources A)

theorem fork_fault (child : Code A) (hl : l ∈ D) (ht : t ∈ D) :
    let σ := Cfg.one Tbl.nil t (early l child) (part l (.num 0)) none
    Start E D Tbl.nil t (part l (.num 0)) none .unit ∧ Fits sem σ emp ∧
      ∃ v, EStep M sem (E).part (D, σ, .unit) v ∧ LFault M sem v.1 v.2.1 := by
  obtain ⟨hs, hf⟩ := starts hl ht
  obtain ⟨z, fit⟩ := (fits_one_iff (c' := early l child)).mp hf
  refine ⟨hs, ⟨z, fit⟩, ?_⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ z.2.2.2.dom)
  simp only [Finset.mem_union, not_or] at ha
  have hat : a ≠ t := fun eq => ha.1.1 (eq ▸ ht)
  let F := occupied l
  let p := part l (.num 0)
  have hp : p ∈ sem F := ⟨_, rfl⟩
  have live : (Cfg.one Tbl.nil t (early l child) p none).pool.val t = some (early l child, p) :=
    FMap.val_single_self ..
  have st := Step.fork («M» := M) («sem» := sem) (g := emp) live (Std.precise F) hp (join_emp p)
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.mpr (by simp [hat]))
    (show a ∉ (FMap.empty : FMap A (PUnit.{1} × Resources A)).dom by simp)
    (TAct.fork a F rfl (join_comm (join_emp (hdl (Heap A) a F)))) fit.prod ha.2
  have e := EStep.mk (part := (E).part) (q := .unit) (D := D) fit st
    (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim ha.1.1 ha.1.2)
  refine ⟨_, e, t, _, hdl (Heap A) a F, FMap.val_insert_self .., ?_⟩
  refine ThrFault.act rfl (join_emp _) ?_
  exact (Std.mt_stepD16 .read l emp).trans ((Std.step_readD16 l emp).trans rfl)

theorem not_valid (l : A) (D : Finset A) (Post : Finset A → Set (PUnit.{1} × Resources A)) :
    ¬ Pool.ValidRuns M sem Post (fun _ => ∅) D (program l) (part l (.num 0)) := by
  unfold program
  intro h
  have hl := Finset.mem_insert_self l D
  obtain ⟨hs, hf, ⟨K, σ, q⟩, step, bad⟩ := fork_fault _ hl hl
  exact (h.runs E _ _ _ _ _ (Finset.subset_insert l D) hs (stopOk_empty _) hf K σ q
    (Sys.Reach.step step)).nofault bad

theorem outside (l : A) (D : Finset A) :
    ¬ NoFault.Domain M sem (fun _ => ∅) D (program l) (part l (.num 0)) := by
  unfold program
  intro h
  have hl := Finset.mem_insert_self l D
  obtain ⟨hs, hf, v, step, bad⟩ := fork_fault _ hl hl
  exact h.free E _ _ _ _ _ (Finset.subset_insert l D) hs (stopOk_empty _) hf v
    (Sys.Reach.step step) (LocalOutcomes.lfault_iff.mp bad)

end SSA.Refinement.ReadBeforeJoin.Proofs
