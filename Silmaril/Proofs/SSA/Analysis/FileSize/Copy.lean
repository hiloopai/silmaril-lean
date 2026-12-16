module

public import Silmaril.SSA.Analysis.FileSize.Defs
public import Silmaril.SSA.Analysis.Memory.Thms

/-! File-size client proofs for SimpleProfiles on Neel Krishnaswami's typed SSA. -/

public section

namespace Silmaril.Proofs.SSA.Analysis.FileSize

open Silmaril.SSA.SimpleProfiles Silmaril.SSA.Analysis Silmaril.SSA.Analysis.FileSize

theorem inputs_sound : inputs.Sound where
  seed _ := True.intro
  next e a {s t} _ st := by
    cases e with
    | select b =>
      change t = ((base b, s.1, ()), s.2) at st
      subst t
      exact List.mem_cons_self
    | again => exact True.intro

theorem outputs_sound : outputs.Sound where
  seed h := List.mem_singleton.mpr h
  next e a {s t} hs st := by
    cases e with
    | select b =>
      change t = ((base b, s.1, ()), s.2) at st
      subst t
      exact hs
    | again => exact List.mem_singleton.mpr st.2

theorem copies {p q : Ptr} {h : Heap}
    (sep : Memory.Separate grants (.store .i64 0) (.load .i64 24) q p) :
    ∃ k, (fileSizeBody.tree (p, q, ())).runMem grants h = some (0#32, k) ∧
      load k .i64 q.toNat = load h .i64 (p.toNat + 24) ∧
      load k .i64 (p.toNat + 24) = load h .i64 (p.toNat + 24) := by
  obtain ⟨wr, rd, apart⟩ := sep
  refine ⟨store h .i64 q.toNat (load h .i64 (p.toNat + 24)), ?_, ?_, ?_⟩
  · erw [fileSize_tree, fileSize_run, ite_eq_left ⟨rd, wr⟩]
  · exact load_store_self _ _ _ _
  · exact load_store_disjoint _ _ _ _ _ _ apart

end Silmaril.Proofs.SSA.Analysis.FileSize
