module

public import Silmaril.Proofs.SSA.BasePreservation.LoopNaturality.Exit
import Silmaril.SSA.BaseS7.Thms

/-! The release example obstructs moving the parameter map inside;
the read example obstructs moving it outside. -/

public section

namespace SSA.BasePreservation.LoopNaturality.Proofs

open Nom Ref SSA.Std Escape Invariant
open Invariant renaming cell → owned
open FixBeta.Read (out input exit body)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

theorem release_left :
    Proven (.lab .tot (emptyExit N) (direct ((entry N (Γ := Γ)).ssubst (dispose N))) (.arr loc (owned N) Fx.detNb)) :=
  wrap Invariant.substituted_label

theorem no_right (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ Proven (.lab m (emptyExit N) (inside (dispose N) (entry N (Γ := Γ))) (.arr loc (owned N) φ)) :=
  fun d => FixBeta.Release.no_fold γ m .none (drop d)

theorem left_needs (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ BaseStructure.On (specs N) (HeapTypicality.effects N) BaseStructure.Standard.NoInv
      (.lab m (emptyExit N) (direct ((entry N (Γ := Γ)).ssubst (dispose N))) (.arr loc (owned N) φ)) :=
  fun h => no_right γ m φ (BaseS7.naturality (dispose N) (entry N) (.fst .stoup) h).1

theorem read_right : Proven (.lab .tot (out N) (inside (exit N) (see N)) (input N .none)) :=
  add (.snd .stoup) FixBeta.Read.folded

/-- Specialize the domain test of BaseStructure.Read to an observer followed by the read.
The matching footprint exhausts the singleton, so its replacement can have any key. -/
theorem impossible (a : N) {D : Finset N} (hD : D ⊆ {a}) :
    ¬ BaseStructure.Read.Admits ((see N).ssubst (exit N)) ((), a) () D := by
  rintro ⟨x, u, F, ⟨b, rfl⟩, hd, hs, go⟩
  change Disjoint {b} F at hd
  have hs : {b} ∪ F ⊆ {a} := hs.trans hD
  have ba : b = a := Finset.mem_singleton.mp (hs (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  subst b
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({a} ∪ F)
  have dis : Disjoint {c} F := Finset.disjoint_singleton_left.mpr (fun h => hc (Finset.mem_union_right _ h))
  have g := (go (Heap.single c (.num 0)) ⟨c, rfl⟩ dis).1
  simp only [Tm.ren, Ren.lift, Ren.wk, Model.val, Model.var] at g
  change a ∈ {c} ∪ F at g
  rcases Finset.mem_union.mp g with h | h
  · exact hc (Finset.mem_union_left _ (Finset.mem_singleton.mpr (Finset.mem_singleton.mp h).symm))
  · exact Finset.disjoint_singleton_left.mp hd h

theorem no_left (m : Mode) (φ : Fx) :
    ¬ Proven (.lab m (out N) (direct ((see N).ssubst (exit N))) (input N φ)) := by
  intro d
  obtain ⟨a⟩ := Infinite.nonempty N
  have g := BaseStructure.Read.necessary (strip d) ((), a) () (Heap.single a (.num 0))
  apply impossible a (Finset.Subset.refl _)
  apply g
  change Heap.single a (.num 0) ∈ (owned N (Γ := [])).sat ((), a)
  simp only [owned, pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var]

theorem right_needs (m : Mode) (φ : Fx) :
    ¬ BaseStructure.On (specs N) (HeapTypicality.effects N) BaseStructure.Standard.NoInv
      (.lab m (out N) (inside (exit N) (see N)) (input N φ)) :=
  fun h => no_left m φ (BaseS7.expand_naturality (exit N) (see N) (.fst .stoup) h).1

end SSA.BasePreservation.LoopNaturality.Proofs
