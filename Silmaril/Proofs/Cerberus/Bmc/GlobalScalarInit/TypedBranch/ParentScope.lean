module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope

open CoreAdapter

private theorem emptyMap {α β γ : Type} (xs : List α) (f : α → Option β) (g : α → Option (List γ))
    (h : ∀ x y, f x = some y → g x = some []) {ys : List β} (run : xs.mapM f = some ys) :
    ∃ out, xs.mapM g = some out ∧ out.flatten = [] := by
  induction xs generalizing ys with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨y,hy,rest,hr,_⟩ := run
    obtain ⟨out,hout,flat⟩ := ih hr
    exact ⟨[]::out,by simp [List.mapM_cons,h x y hy,hout],flat⟩

theorem noSpawnProof (s : Scope) (n : Nat) (p : Path) (body : Body) (t : Order.Tree)
    (h : Order.resolve s n p body = some t) : spawns s n p body = some [] := by
  induction n generalizing p body t with
  | zero => simp [Order.resolve] at h
  | succ n ih =>
    rcases body with ⟨ann,node⟩
    cases node
    case' pure | action => rfl
    case' bound b | let_ _ _ b => exact ih _ _ _ h
    case' save | run =>
      simp only [Order.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨b,hb,hr⟩ := h
      simp [spawns,hb,ih _ _ _ hr]
    case' if_ q l r =>
      simp only [Order.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨x,hx,y,hy,_⟩ := h
      simp [spawns,ih _ _ x hx,ih _ _ y hy]
    case' sseq pat l r | wseq pat l r =>
      simp only [Order.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨x,hx,y,hy,_⟩ := h
      simp [spawns,ih _ _ x hx,ih _ _ y hy]
    all_goals try solve | simp [Order.resolve] at h
    all_goals
      simp only [Order.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨ts,ht,_⟩ := h
      obtain ⟨out,ho,flat⟩ := emptyMap _ _ _ (fun _ t ht => ih _ _ t ht) ht
      simp [spawns,ho,flat]

theorem initializerNoSpawnProof (s : Scope) (g : Syntax) : spawns s 6 [] g.body = some [] := by
  simp [Syntax.body, spawns]

theorem checkProof (g : Syntax) (s : Scope) (n : Nat) (p : Path) (body : Body) (t : Order.Tree)
    (h : Order.resolve s n p body = some t) : check g s n p body = some initial := by
  simp [check,initializerNoSpawnProof,noSpawnProof s n p body t h,unchanged]

theorem emptyAswProof (m : Preexec.ActionMap.Table) (tid : Int)
    (input : Preexec.ActionMap.Input) (out : Preexec.ActionMap.Projected)
    (h : Preexec.ActionMap.project m initial.parents tid input.actions input.prod input.deps = some out) :
    out.asw = [] := by
  obtain ⟨prod,_,_,_,_,_,_,_,_,_,_,eq,_⟩ :=
    (Preexec.ActionMap.project_eq_some_iff _ _ _ _ _ _ _).mp h
  simp [eq,initial,Preexec.ActionMap.related]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope
