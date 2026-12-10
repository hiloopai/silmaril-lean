module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Depth.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Proofs

open Core Core.Dynamics Continuation.Inline

theorem entered (d : Nat) (s : Stack) (a : Site) (t : Stack) :
    enter d s a = some t ↔ s.count a.name < a.limit d ∧
      t = a.name :: s ∧ t.count a.name = s.count a.name + 1 ∧ t.tail = s := by
  unfold enter
  split <;> simp_all [eq_comm]

theorem miss {n m : Nat} {b : Body} (h : plain n b = true) (le : n ≤ m) (label : Sym) :
    findLabel label m b = some none := by
  induction n generalizing b m with
  | zero => simp [plain] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have lt := Nat.le_of_succ_le_succ le
      obtain ⟨ann, node⟩ := b
      cases node <;> simp only [plain, Bool.false_eq_true, Bool.and_eq_true] at h
      case case_ x arms =>
        split at h
        · simp only [Bool.and_eq_true] at h
          simp [findLabel, ih h.1 lt, ih h.2 lt, List.mapM_cons]
        · contradiction
      all_goals first | rfl | simp [findLabel, ih h.1 lt, ih h.2 lt]

theorem erased {n m : Nat} {b : Body} {raw : EE} (h : plain n b = true)
    (he : erase m b = some raw) : saves raw = [] := by
  induction n generalizing b m raw with
  | zero => simp [plain] at h
  | succ n ih =>
    cases m with
    | zero => simp [erase] at he
    | succ m =>
      obtain ⟨ann,node⟩ := b
      cases node <;> simp only [plain, Bool.false_eq_true, Bool.and_eq_true] at h
      case case_ x arms =>
        split at h
        · simp only [Bool.and_eq_true] at h
          simp [erase, List.mapM_cons, Option.bind_eq_some_iff] at he
          obtain ⟨_,_,_,ha,_,hb,rfl⟩ := he
          simp [saves,savesCases,ih h.1 ha,ih h.2 hb]
        · contradiction
      case unseq xs =>
        simp [erase, Option.bind_eq_some_iff] at he
        obtain ⟨ys, hy, rfl⟩ := he
        rw [saves]
        induction xs generalizing ys with
        | nil => simp at hy; subst ys; rfl
        | cons a l il =>
          simp [List.mapM_cons, Option.bind_eq_some_iff] at hy
          obtain ⟨_, ha, _, hl, rfl⟩ := hy
          simp only [List.all_cons, Bool.and_eq_true] at h
          simp [savesList, ih h.1 ha, il h.2 _ hl]
      all_goals simp [erase, Option.bind_eq_some_iff] at he
      all_goals first
        | (obtain ⟨_,_,rfl⟩ := he; rfl)
        | (obtain ⟨_,ha,_,hb,rfl⟩ := he; simp [saves,ih h.1 ha,ih h.2 hb])
        | (obtain ⟨_,_,_,ha,_,hb,rfl⟩ := he; simp [saves,ih h.1 ha,ih h.2 hb])

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Proofs
