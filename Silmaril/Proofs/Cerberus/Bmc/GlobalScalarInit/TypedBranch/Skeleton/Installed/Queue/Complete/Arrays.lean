module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs

theorem store_select (a : Cells) (i j : Int) (v : Base) :
    (a.store i v).select j = if i = j then v else a.select j := by
  by_cases eq : i = j
  · simp [Cells.select,Cells.store,eq]
  · simp [Cells.select,Cells.store,List.lookup_cons,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)]

private theorem fresh (xs : List (Int × Base)) :
    ∃ i : Int, ∀ p ∈ xs, p.1 < i := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨i,h⟩ := ih
    refine ⟨max i a.1 + 1,fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | mem
    · omega
    · have := h p mem
      omega

private theorem outside (a : Cells) (i : Int) (h : ∀ p ∈ a.writes, i ≠ p.1) :
    a.select i = a.fallback := by
  have e : a.writes.lookup i = none :=
    List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr (h p hp)
  simp [Cells.select,e]

theorem extensional (a b : Cells) : a.equal b = true ↔ a.select = b.select := by
  simp only [Cells.equal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨same,checked⟩
    funext i
    by_cases mem : ∃ p ∈ a.writes ++ b.writes, i = p.1
    · obtain ⟨p,hp,rfl⟩ := mem
      exact checked p hp
    have h : ∀ p ∈ a.writes ++ b.writes, i ≠ p.1 := fun p hp e => mem ⟨p,hp,e⟩
    rw [outside a i (fun p hp => h p (List.mem_append_left _ hp)),
        outside b i (fun p hp => h p (List.mem_append_right _ hp)),same]
  · intro e
    obtain ⟨i,h⟩ := fresh (a.writes ++ b.writes)
    have eq := congrFun e i
    rw [outside a i (fun p hp => by have := h p (List.mem_append_left _ hp); omega),
        outside b i (fun p hp => by have := h p (List.mem_append_right _ hp); omega)] at eq
    exact ⟨eq,fun p _ => congrFun e p.1⟩

theorem arrays (a b : Loaded Cells) :
    arrayEqual a b = true ↔ arrayMeaning a = arrayMeaning b := by
  cases a <;> cases b <;> simp [arrayEqual,arrayMeaning,extensional]

theorem payload (a b : Payload) : a.equal b = true ↔ a.meaning = b.meaning := by
  cases a <;> cases b <;> simp [Payload.equal,Payload.meaning,arrays]

theorem equality (s : Ty) (a b : s.Val) :
    s.equal a b = true ↔ Equivalent s a b := by
  cases s <;> simp [Equivalent,Ty.equal,extensional,arrays,payload]
  cases a <;> cases b <;> simp

theorem congruent {s t : Ty} (op : Unary s t) (a b : s.Val)
    (h : Equivalent s a b) : Equivalent t (op.act a) (op.act b) := by
  cases op <;> simp only [Equivalent,Unary.act] at *
  all_goals try subst b; rfl
  all_goals
    cases a <;> cases b <;>
      simp_all [Payload.meaning,Payload.getBase,Payload.getArray,Payload.isBase,
        arrayMeaning,Loaded.spec,Loaded.ctype,Loaded.payload]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs
