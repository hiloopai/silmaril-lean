module

public import Silmaril.Process.MaurerITree.Example
public import Silmaril.Process.AbstractIO.Thms

public section

namespace Silmaril.Proofs.Process.MaurerITree

open Silmaril.Process
open Silmaril.Process.MaurerITree
open Silmaril.Process.MaurerITree.Example
open Silmaril.Semantics
open Silmaril.Elgot.ITree

private theorem ret_bind {E : Type → Type} {A B : Type} (a : A) (k : A → Tree E B) :
    (ret a >>= k) = k a := pure_bind a k

private noncomputable def writeTree :
    ITreeTrace.Program (Service Unit Unit AbstractIO.signature) PUnit :=
  vis (osEvent Unit Unit (os := AbstractIO.signature) request) (fun _ => ret ())

private theorem lower_example :
    lower code = vis (localEvent (TestName := Unit) AbstractIO.signature (.inl ()))
      (fun _ => vis (localEvent (OpName := Unit) AbstractIO.signature (.inr ())) (fun b => if b then writeTree else ret ())) := by
  have halt := PGA.extract_halt code 3 rfl
  have write := PGA.extract_basic code 2 (.call request (fun reply => reply.isOk)) rfl
  have test := PGA.extract_pos code 1 (.local (.inr ())) rfl
  have set := PGA.extract_basic code 0 (.local (.inl ())) rfl
  rw [lower, PGA.extract, set]
  simp only [Interpret.fold_vis, handleAction, trigger, Silmaril.Elgot.ITree.vis_bind, ret_bind]
  congr 1
  funext reply
  rw [show 0 + 1 = 1 by rfl, test]
  simp only [Interpret.fold_vis, handleAction, trigger, Silmaril.Elgot.ITree.vis_bind, ret_bind]
  congr 1
  funext b
  cases b
  · change Interpret.fold handleAction (PGA.extractAt code 3) = ret ()
    rw [halt]
    exact Interpret.fold_ret handleAction ()
  · rw [show 1 + (if true then 1 else 2) = 2 by rfl, write]
    simp only [Interpret.fold_vis, handleAction, trigger, Silmaril.Elgot.ITree.vis_bind,
      ret_bind, pure_bind, Function.comp_apply, show 2 + 1 = 3 by rfl, halt]
    change (vis (osEvent Unit Unit (os := AbstractIO.signature) request)
      (fun _ => Interpret.fold handleAction (ret ()))) = writeTree
    simp only [Interpret.fold_ret, writeTree]
    rfl

theorem example_run :
    ITreeTrace.Sequential (sumKernel machine.kernel AbstractIO.kernel) 3 (lower code)
      ((fun _ => false), before) [.inl (), .inl (), .inr observation]
      (.returned (fun _ => ())) ((fun _ => true), after) := by
  rw [lower_example]
  unfold ITreeTrace.Sequential
  refine .exchange (reply := true) (after := ((fun _ => true), before)) (out_vis ..) ?_ ?_
  · exact ⟨.returned true (fun _ => true), rfl, rfl⟩
  · refine .exchange (reply := true) (after := ((fun _ => true), before))
      (by rw [Function.update_self]; exact out_vis ..) ?_ ?_
    · exact ⟨.returned true (fun _ => true), rfl, rfl⟩
    · refine .exchange (reply := Except.ok 1) (after := ((fun _ => true), after))
        (by rw [Function.update_self]; exact out_vis ..) ?_ ?_
      · exact ⟨.returned (.ok 1) after, AbstractIO.step_completion 0 before request, rfl⟩
      · exact .returned fun tid => by cases tid; rw [Function.update_self]; exact out_ret ..

end Silmaril.Proofs.Process.MaurerITree
