module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Realization.Defs
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Thms
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Thms
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Thms
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Thms
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Proofs

open Core Core.Dynamics Core.MemoryTrace Initialized.Operational PreexecCat
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

private theorem memory {f : Program} {ls : Labels} {s t : State} {name : String}
    (h : MemoryTrace.Step f ls false s (some name) t) : Dynamics.Step f ls s (.memory name) t := by
  cases h with
  | memory req =>
    refine Dynamics.Step.respond (Interleave.live_of_requestAux f ls req (fun _ h => nomatch h)) ?_
    unfold request
    simp only [req]
    exact Respond.memory

private theorem ids (p : Profile Unit) (i j : Fin 2) :
    (i = 0 ∧ j = 1) ↔
      actionId p.generated.preexec i = 0 ∧ actionId p.generated.preexec j = 2 := by
  have zero : actionId p.generated.preexec (0 : Fin 2) = 0 := rfl
  have one : actionId p.generated.preexec (1 : Fin 2) = 2 := rfl
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [zero, one]

theorem agreement (p : Profile Unit) (b : Bool) {ρ : Model} (hs : (query p b).Holds ρ)
    (f : Program) (ls : Labels) (env : Env) (m : Mem.Concrete.State) (k : List Frame)
    (hf : env.lookup p.flag = some (boolean b))
    (read : b = true → env.lookup p.ptr =
      some (.object (.pointer (.allocated p.input.allocation p.input.base.index))) ∧ Slot p m) :
    Agreement p b ρ f ls env m k := by
  obtain ⟨z, hz, hm⟩ := (Symbolic.holds_iff p b ρ).mp hs
  have eq : raw ρ = z := by simp [raw, WitnessSmt.readInt, hz]
  obtain ⟨hr, out⟩ := outcome p hm
  have src := sourceFacts p f 0 hm.2
  obtain ⟨r, gen, _⟩ := src.body
  refine ⟨eq.symm ▸ hz, ?_, src, ⟨r, gen, SelectedRead.readout gen f env 0 hf hm.2⟩,
    ⟨hr, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [eq]; exact hm
  · rw [eq]; exact out
  · intro i j
    dsimp only
    rw [src.decoded, eq]
    exact (out.edge i j).trans (and_congr_right fun _ => ids p i j)
  · change (if Selected.decodeTags 1 ρ 0 then some (raw ρ) else none) = _
    rw [src.decoded, eq]
    cases b
    · rfl
    · rw [(out.selected rfl).2]
  · have run := Operational.runWith p f ls m env k b hf read
    cases b
    · exact run
    · rw [eq, (out.selected rfl).2]
      exact run
  · rintro rfl
    obtain ⟨before, step, _⟩ := loadWith p f ls m env k hf (read rfl).1 (read rfl).2
    rw [eq, (out.selected rfl).2]
    exact ⟨before.sound, memory step⟩

open Installed

private theorem path {v : Signed} {b : Bool} {ρ : Model} {s : State} {ls : Labels} {env : Env}
    {m : Mem.Concrete.State} (h : Completion v b s ls env m)
    (a : Agreement (profile v) b ρ (file v b) ls env m (stack v b)) :
    linked v b ρ s ls m := by
  obtain ⟨mem, k, k', ⟨pre, init, grade⟩, write, dispatch⟩ := h.write
  have storeStep := memory write
  let endBody := resultAt (profile v) b (raw ρ) m (stack v b)
  let next := if b then readyLoad (profile v) m (stack v b) else endBody
  let reads : List Label := if b then [.memory "Load"] else []
  have split : Run (file v b) ls ⟨.effectExpr (erased (profile v)) env, stack v b, m⟩ [] next ∧
      (lts (file v b) ls).MTr next reads endBody := by
    cases b
    · exact ⟨a.body, .refl⟩
    · obtain ⟨silent, load⟩ := a.load rfl
      exact ⟨silent, .stepL load .refl⟩
  have last : endBody = Return.bodyResult v b m := by
    obtain ⟨_, out, _⟩ := a.decoded
    unfold endBody
    cases b
    · rfl
    · rw [(out.selected rfl).2]
      rfl
  have tail := h.tail
  rw [← last] at tail
  obtain ⟨gap, mid, empty⟩ := dispatch.trans split.1
  exact ⟨mem, k, k', pre, gap, init, grade, storeStep, mid, empty, split.2, tail,
    init.comp _ (.stepL storeStep ((mid.comp _ split.2).comp _ tail))⟩

theorem realize (v : Signed) (b : Bool) {q : Script} {ρ : Model}
    (gen : compile (profile v) b = some q) (hs : q.Holds ρ) :
    ∃ s ls env m, Realization v b ρ s ls env m := by
  rw [Symbolic.emits] at gen
  cases gen
  obtain ⟨s, ls, env, m, h⟩ := complete v b
  have a := agreement (profile v) b hs (file v b) ls env m (stack v b) h.guard (fun _ => ⟨h.pointer, h.slot⟩)
  refine ⟨s, ls, env, m, h, a, ?_, path h a⟩
  rw [a.projection]
  cases b <;> rfl

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Proofs
