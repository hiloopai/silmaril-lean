module

public import Silmaril.SSA.CallsABI.Thms
public import Silmaril.SSA.SQLite.CallsABI.Fragment

public section
namespace Silmaril.Proofs.SSA.SQLite.CallsABI

export Silmaril.SSA.CallsABI (bind_assoc frames_bind inline_call refine_bind ret_bind lower_let_inline)

open Silmaril.SSA.SQLite.CallsABI
variable {W E : Type}

theorem lower_enter (m : Model W E) :
    lower? m enterTerm = some (fun xs => pthreadMutexEnter m xs.1) := by
  simp only [enterTerm, lower?, Site.app, bind, Option.bind, pure]
  apply congrArg some
  funext xs
  erw [ret_bind, ret_bind, ret_bind, bind_assoc]
  simp only [ret_bind]
  rfl

theorem enter_iff (m : Model W E) (p : BitVec 64) (w : W) (tr : List E) (w' : W) :
    pthreadMutexEnter m p w tr () w' ↔ ∃ rc, lockSite.call m (p, ()) w tr rc w' := by
  constructor
  · rintro ⟨_, _, x, _, call, ⟨rfl, _, rfl⟩, rfl⟩
    exact ⟨x, by simpa only [List.append_nil] using call⟩
  · rintro ⟨rc, h⟩
    exact ⟨tr, w', rc, [], h, ⟨rfl, rfl, rfl⟩, (List.append_nil tr).symm⟩

end Silmaril.Proofs.SSA.SQLite.CallsABI
