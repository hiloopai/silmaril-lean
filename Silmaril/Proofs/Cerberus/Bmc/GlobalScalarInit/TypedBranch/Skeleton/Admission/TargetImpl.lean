module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

private theorem preserve {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (old : DependencyGrid.Holds a k d src p en it)
    (replay : replays (restrict a) src p en = true) : DependencyGrid.Holds (apply a) k d src p en it := by
  simp only [replays, CommonWindow.replays, Bool.and_eq_true] at replay
  have core := replay.1.1.1.1
  have bind : BindSupport.Holds (restrict a) src p en it := by
    have prev := old.previous.previous
    refine ⟨⟨prev.previous.inventory, ?_, beq_iff_eq.mp core.2, ?_⟩, prev.inventory, ?_⟩
    · exact fun r hr => beq_iff_eq.mp (List.all_eq_true.mp core.1 r hr)
    · intro r hr
      exact ⟨(prev.previous.common r hr).1, beq_iff_eq.mp (List.all_eq_true.mp replay.1.1.1.2 r hr)⟩
    · intro r hr
      obtain ⟨q,hq,ha,_⟩ := prev.added r hr
      have v := List.all_eq_true.mp replay.1.1.2 r hr
      rw [hq, Option.any_some] at v
      exact ⟨q,hq,ha,beq_iff_eq.mp v⟩
  have powers : BinaryPowers.Holds (restrict a) src p en it :=
    ⟨bind, old.previous.inventory, old.previous.count, fun ri hr =>
      ⟨(old.previous.binary ri hr).1, beq_iff_eq.mp
        (List.all_eq_true.mp replay.1.2 ri.1 (List.fst_mem_of_mem_zipIdx hr))⟩⟩
  refine ⟨BinaryPowers.preserve_fallback supplement powers, old.projected,
    old.inventory, old.count, old.coverage, ?_⟩
  rintro ⟨⟨c,r⟩,i⟩ hr
  obtain ⟨source,attachment,_⟩ := old.grid ((c,r),i) hr
  have value := List.all_eq_true.mp replay.2 r (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hr)).2
  exact ⟨source, attachment, BinaryPowers.eval_preserve_fallback (restrict a) supplement _ _ _ _ (beq_iff_eq.mp value)⟩

theorem certify {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (old : DependencyGrid.Holds a k d src p en it) (inventory : indexed src p it = true)
    (replay : replays (restrict a) src p en = true) (ok : check (apply a) p en it = true) : Holds (apply a) k d src p en it := by
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨preserve old replay, inventory, ⟨beq_iff_eq.mp ok.1.1.1.2, beq_iff_eq.mp ok.1.1.2⟩, ok.1.2, ?_⟩
  rintro ⟨⟨c,r⟩,i⟩ hr
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 ((c,r),i) hr)
  exact ⟨h.1, beq_iff_eq.mp h.2⟩

theorem extend {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (fallback : Algebra) (old : Holds a k d src p en it) : Holds (merge a fallback) k d src p en it := by
  have keep := BinaryPowers.eval_preserve_fallback a fallback
  have grid := old.previous
  refine ⟨⟨BinaryPowers.preserve_fallback fallback grid.previous, grid.projected, grid.inventory,
    grid.count, grid.coverage, ?_⟩, old.inventory, old.count, old.shared, ?_⟩
  · rintro ⟨⟨c,r⟩,i⟩ hr
    obtain ⟨srcBit, attach, v⟩ := grid.grid ((c,r),i) hr
    exact ⟨srcBit, attach, keep _ _ _ _ v⟩
  · rintro ⟨⟨c,r⟩,i⟩ hr
    obtain ⟨attach,v⟩ := old.implementation ((c,r),i) hr
    exact ⟨attach, keep _ _ _ _ v⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl
