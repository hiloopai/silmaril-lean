module

public import Silmaril.SSA.SimpleProfiles.Defs
public import Silmaril.SSA.SQLite.CallsABI.Thms

/-! # Proofs for finite helper-call trees -/

public section

namespace Silmaril.Proofs.SSA.SimpleProfiles

open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI hiding pthreadMutexEnter

variable {α β W E L B : Type} {env inner : Env}

theorem runCalls_bind (m : Model W E) (p : Tree (wrappers env) α)
    (k : α → Tree (wrappers env) β) :
    (p.bind k).runCalls m = (p.runCalls m).bind (fun r => (k r).runCalls m) := by
  induction p with
  | done a => exact (ret_bind a (fun r => (k r).runCalls m)).symm
  | ask op a next ih =>
    simp only [Tree.bind, Tree.runCalls, bind_assoc]
    exact congrArg (Rel.bind (Site.call op m a)) (funext ih)

theorem runCalls_expand (m n : Model W E) (p : Tree (wrappers env) α)
    (impl : (s : Site env) → s.decl.sig.Args → Tree (wrappers inner) s.decl.sig.Ret)
    (checked : ∀ s a, (impl s a).runCalls n = s.call m a) :
    (p.expand impl).runCalls n = p.runCalls m := by
  induction p with
  | done => rfl
  | ask op a next ih =>
    simp only [Tree.expand, Tree.runCalls]
    erw [runCalls_bind, checked]
    exact congrArg (Rel.bind (Site.call op m a)) (funext ih)

theorem runCalls_frames (m : Model W E) (p : Tree (wrappers env) α)
    (view : W → L → B) (writes : Site env → L → Prop)
    (siteFrame : ∀ (s : Site env) a, (s.call m a).frames view (writes s)) :
    (p.runCalls m).frames view (fun l => ∃ s, writes s l) := by
  induction p with
  | done =>
    intro w tr r w' ok l _
    rw [ok.2.2]
  | ask op a next ih =>
    intro w tr r w' ok l outside
    obtain ⟨_, _, x, _, call, rest, _⟩ := ok
    exact (ih x _ _ _ _ rest l outside).trans
      (siteFrame op a _ _ _ _ call l (fun hw => outside ⟨op, hw⟩))

theorem runCalls_events (m : Model W E) (p : Tree (wrappers env) α)
    (permits : Site env → E → Prop)
    (handlers : ∀ (s : Site env) a w tr r w', s.call m a w tr r w' →
      ∀ e ∈ tr, permits s e) :
    ∀ w tr v w', p.runCalls m w tr v w' → ∀ e ∈ tr, ∃ s, permits s e := by
  induction p with
  | done =>
    intro w tr v w' ok e he
    simp [ok.1] at he
  | ask op a next ih =>
    intro w tr v w' ok e he
    obtain ⟨_, _, x, _, call, rest, rfl⟩ := ok
    cases List.mem_append.mp he with
    | inl h => exact ⟨op, handlers op a _ _ _ _ call e h⟩
    | inr h => exact ih x _ _ _ _ rest e h

theorem runCalls_returns (m : Model W E) (p : Tree (wrappers env) α) (w : W)
    (available : ∀ (s : Site env) a w₀, (s.call m a).returns w₀) :
    (p.runCalls m).returns w := by
  induction p generalizing w with
  | done a => exact ⟨[], a, w, rfl, rfl, rfl⟩
  | ask op a next ih =>
    obtain ⟨tr, x, mid, call⟩ := available op a w
    obtain ⟨u, v, w', rest⟩ := ih x mid
    exact ⟨tr ++ u, v, w', tr, mid, x, u, call, rest, rfl⟩

end Silmaril.Proofs.SSA.SimpleProfiles
