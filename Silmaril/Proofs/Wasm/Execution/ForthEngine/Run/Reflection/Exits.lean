module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
public import Silmaril.Wasm.Abstract.HostCall.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Run.Budget.Thms
import Silmaril.Wasm.Execution.Core.Sim.Segments

/-! # Exits reached by the branch at the end of a poll -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics SingleThreaded.Det

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {n m : Nat} {cont body : Expr} {x : LabelIdx} {rest out : List Admin}

theorem noLabelExit (h : LabelExit n cont [.label m body rest] out) : False := by
  generalize eq : [Admin.label m body rest] = is at h
  have head := congrArg fnv eq
  cases h with
  | vals | brZero | brSucc | ret | trap | throw =>
    simp [List.append_assoc, fnv, Admin.val?] at head
  | returnCall hc =>
    rcases Admin.isReturnCallRef_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [List.append_assoc, fnv, Admin.val?] at head

theorem branchOut (h : LabelExit n cont (.plain (.br x) :: rest) out) :
    out = if x.toNat = 0 then expression cont else [.plain (.br (labelPred x))] := by
  generalize eq : Admin.plain (.br x) :: rest = is at h
  have head := congrArg fnv eq
  cases h with
  | vals | ret | trap | throw =>
    simp [List.append_assoc, fnv, Admin.val?] at head
  | returnCall hc =>
    rcases Admin.isReturnCallRef_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [List.append_assoc, fnv, Admin.val?] at head
  | brZero hz hn =>
    simp [List.append_assoc, fnv, Admin.val?] at head
    obtain ⟨⟨rfl, rfl⟩, rfl, _⟩ := head
    simp [hz]
  | brSucc hp =>
    simp [List.append_assoc, fnv, Admin.val?] at head
    obtain ⟨rfl, rfl, _⟩ := head
    simp [Nat.ne_of_gt hp]

theorem resultInj {a b : Result} (h : a.toAdmin = b.toAdmin) : a = b := by
  have head := congrArg fnv h
  cases a <;> cases b <;> simp [Result.toAdmin, fnv, Admin.val?] at head <;> simp_all

theorem fromStuck {c d : Config H} (h : ∀ e, ¬ Step P host c e) (p : Steps P host c d) : c = d :=
  p.cases_head.elim id (fun ⟨_, he, _⟩ => (h _ he).elim)

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
