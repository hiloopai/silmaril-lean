module

public import Silmaril.Wasm.Component.ForthVM.Linked.Model.Thms
public import Silmaril.Wasm.Execution.ForthLinked.Thms

/-! # Preservation and reflection of terminal outcomes for a named root call -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Linked.Proofs
open Component Component.Reference Component.Reference.DirectLift
open Institution.DirectLiftTerminal Runtime Execution Execution.Core SingleThreaded

variable (d : Dictionary) (P : Numerics.Profile) (prof : ProfileKind) (code input : ForthVM.Cell)
  (out : CallOutcome) (store : Store Nat)

theorem model_iff : Reaches P prof d.module code input out store ↔
    (model d P prof code input).reaches out store := by
  constructor
  · rintro ⟨cfg, owner, exports, f, final, init, named, call, hs⟩
    obtain ⟨rfl, rfl, rfl⟩ := (instantiates_iff d P prof _ _ _).mp init
    have : f = ⟨0⟩ := (Option.some.inj named).symm
    subst f
    exact ⟨final, call, hs⟩
  · rintro ⟨final, call, hs⟩
    exact ⟨_, _, _, ⟨0⟩, final, (instantiates_iff d P prof _ _ _).mpr ⟨rfl, rfl, rfl⟩,
      rfl, call, hs⟩

theorem reaches_iff : Reaches P prof d.module code input out store ↔
    coreReaches P Wrapper.evalExport (invoke (d.state Nat) d.entry [.i32 code, .i32 input])
      out store := by
  rw [model_iff, ComponentModel.reaches_iff, reduct]

variable {P code input out store} {t : Store Nat} {r : Result} {o : GrowOracle}

theorem reaches_of_runs (h : ForthLinked.Runs P Det.noHost d.word (d.state Nat) code (.one input) t r)
    (report : Reports Wrapper.evalExport out r) :
    Reaches P prof d.module code input out t := by
  apply (reaches_iff d P prof code input out t).mpr
  have steps := ForthLinked.invoke_steps (fun _ _ _ _ _ h => h.elim) (installed d) h
  exact ⟨_, r, ⟨steps, rfl⟩, report, rfl⟩

theorem reaches_iff_of_runs
    (h : ForthLinked.Runs (profile o) Det.noHost d.word (d.state Nat) code (.one input) t r) :
    Reaches (profile o) prof d.module code input out store ↔
      Reports Wrapper.evalExport out r ∧ store = t := by
  rw [reaches_iff, coreReaches]
  simp only [ForthLinked.finishes_iff (installed d) h]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, report, hs⟩
    exact ⟨report, hs⟩
  · rintro ⟨report, hs⟩
    exact ⟨_, r, ⟨rfl, rfl⟩, report, hs⟩

theorem adequate {I : Store Nat → Prop}
    (word : ForthLinked.WordFinishesOn (profile o) Det.noHost d.word I) (init : I (d.state Nat)) :
    Reaches (profile o) prof d.module code input out store ↔
      ∃ r, ForthLinked.Runs (profile o) Det.noHost d.word (d.state Nat) code (.one input) store r ∧
        Reports Wrapper.evalExport out r := by
  constructor
  · intro call
    obtain ⟨t, r, run⟩ := ForthLinked.exists_run word init code input
    obtain ⟨report, rfl⟩ := (reaches_iff_of_runs d prof run).mp call
    exact ⟨r, run, report⟩
  · rintro ⟨_, run, report⟩
    exact reaches_of_runs d prof run report

theorem reports_value (out : CallOutcome) (v : BitVec 64) :
    Reports Wrapper.evalExport out (.values [.i64 v]) ↔
      out = .resolved (some [.int .s64 v.toInt]) := by
  have flatten : [Core.Val.i64 v].mapM toFlat? = some [Flat.i64 v] := rfl
  have lift : liftArgs Wrapper.evalExport.ty.results [Flat.i64 v] = some [Component.Val.s64 v] := rfl
  rcases out with (_ | vs) | _ | _ <;> simp [Reports, flatten, lift, toRefVal]

end Silmaril.Wasm.ForthVMComponent.Linked.Proofs
