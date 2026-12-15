module

public import Silmaril.Wasm.Component.ForthVM.Linked.Thms
public import Silmaril.Wasm.Component.Reference.DirectLift.Session.Thms

/-! # Returning from an interpreter error on the same instance -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Linked.Proofs
open Component Component.Reference Component.Reference.DirectLift Runtime
open Execution Execution.Core SingleThreaded

private def d := dictionary .inc

private def query (c : BitVec 32) : Session.Query d.scalar :=
  ⟨Wrapper.evalExport, Wrapper.args c 10, d.question c 10, 0⟩

theorem recover (P : Numerics.Profile) (prof : ProfileKind) :
    ∃ cfg owner exports final,
      Instantiates prof (refHost P).hr (refHost P).dispatch (initConfig ()) component
        [("dict", .coreModule ForthLinked.Example.inc.module)] cfg owner exports ∧
      Session.Run (Session.namedCall P prof exports) cfg 0
        [("eval", [.int .u32 0x72, .int .u32 10]), ("eval", [.int .u32 0x77, .int .u32 10])] final
        [.resolved (some [.int .s64 (-2)]), .resolved (some [.int .s64 12])] ∧
      Session.storeOf final = (dictionary .inc).state Nat := by
  let cfg := (wire d.module).ready (d.state (CanonHost (core3P P))) d.entry
  let funcs : List (CFuncInst (core3P P)) := [.lifted d.entry (wire d.module).liftType {} ⟨0⟩]
  have ready : Ready d.scalar funcs 0 cfg := by
    refine ⟨_, _, _, rfl, (boundary d P 0 0).wellFormed, .inl rfl, ?_⟩
    constructor <;> intro _ mem <;> cases mem
  have bound (c) : Session.Bound funcs [("eval", ⟨0⟩)] (query c) :=
    .ofBoundary rfl rfl (boundary d P c 10)
  have step (k c) : Session.coreCall P d.scalar (d.state Nat) k (query c) (d.state Nat)
      (.resolved (some [.int .s64 (ForthLinked.pureSpec ForthLinked.Example.inc.apply c 10).toInt])) := by
    have steps := ForthLinked.invoke_steps (fun _ _ _ _ _ h => h.elim) (installed d)
      (ForthLinked.example_runs P Det.noHost .inc c 10)
    exact ⟨_, _, ⟨steps, rfl⟩, (reports_value _ _).mpr rfl, rfl⟩
  have both : Session.Run (Session.coreCall P d.scalar) (Session.storeOf cfg) 0
      [query 0x72, query 0x77] (d.state Nat)
      [.resolved (some [.int .s64 (-2)]), .resolved (some [.int .s64 12])] :=
    .ret (step 0 0x72) (.ret (step 1 0x77) (.nil _ _))
  obtain ⟨final, run, same⟩ := (Session.run_iff (prof := prof) (exports := [("eval", ⟨0⟩)])
    ready (by simp [bound])).mpr both
  exact ⟨cfg, _, _, final, (instantiates_iff d P prof _ _ _).mpr ⟨rfl, rfl, rfl⟩, run, same.symm⟩

end Silmaril.Wasm.ForthVMComponent.Linked.Proofs
