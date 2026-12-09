module

public import Silmaril.Semantics.MaurerExamples.Defs

/-! Word embeddings and obstructions to a converse. -/

public section

namespace Silmaril.Proofs.Semantics.MaurerExamples

open CategoryTheory
open Silmaril.Semantics.MaurerExamples Silmaril.Semantics.MaurerMachine

theorem liftOp_injective : Function.Injective liftOp := by
  intro a b he
  let f := includeBit Bank.zero
  apply Bit.computer.op_ext
  intro s
  apply Function.LeftInverse.injective (project_embed Bank.zero)
  change f.state _ = f.state _
  rw [f.map_step, f.map_step, show f.op a = f.op b from he]

theorem includeFlag_faithful (r : Bank.Registers) : (includeFlag r).stateFunctor.Faithful := by
  constructor
  intro s t p q he
  apply Word.Hom.ext
  apply List.map_injective_iff.mpr (show Function.Injective Bank.Action.onFlag from
    fun _ _ e => Bank.Action.onFlag.inj e)
  exact congrArg Word.Hom.word he

theorem includeFlag_not_full (r : Bank.Registers) : ¬(includeFlag r).stateFunctor.Full := by
  intro h
  let s : Bit.machine.StateObj := Bit.state false
  let F := (includeFlag r).stateFunctor
  let a := Bank.Action.load 0 (r.val 0)
  let p : F.obj s ⟶ F.obj s := ⟨[a], by
    change Bank.machine.step (.load 0 (r.val 0)) (Bank.state false r) = Bank.state false r
    simp⟩
  obtain ⟨q, hq⟩ := h.map_surjective p
  have hw : q.word.map Bank.Action.onFlag = [a] := congrArg Word.Hom.word hq
  have hm : a ∈ q.word.map Bank.Action.onFlag := hw.symm ▸ List.mem_singleton_self a
  obtain ⟨b, _, hb⟩ := List.mem_map.mp hm
  dsimp [a] at hb
  cases hb

theorem no_projection (f : Computer.Hom Bank.computer Bit.computer) : f.state ≠ project := by
  intro he
  let s := Bank.state false Bank.zero
  let t := Bank.state false (Bank.write Bank.zero 0 1)
  let o := Bank.operation (.test 0)
  have eq : f.state s = f.state t := by rw [he]; rfl
  have same : f.state (Bank.computer.step o s) = f.state (Bank.computer.step o t) := by
    rw [f.map_step, f.map_step, eq]
  rw [he] at same
  have hn : false = true := congrArg (fun b : Bit.State => b.val ()) same
  cases hn

end Silmaril.Proofs.Semantics.MaurerExamples
