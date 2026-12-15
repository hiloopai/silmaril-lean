module

public import Silmaril.Wasm.Component.ForthEngine.Engine.Init
public import Silmaril.Wasm.Component.ForthEngine.Engine.Link
import Silmaril.Wasm.Component.ForthEngine.Session.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Assembly.Thms

/-! # Repeated use of the Core initializer through one canonical lift -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs
open Execution.Core Execution.ForthEngine SingleThreaded Component Numerics

variable {P : Profile} {mi : ModuleInst} {s t u : Store Nat} {os : List CallOutcome}

private def returns (P : Profile) (mi : ModuleInst) (s : Store Nat) (xs : List (Input true))
    (t : Store Nat) (os : List CallOutcome) : Prop :=
  ∃ rs, Session.Run (coreStep P mi) s xs t rs ∧ Observations xs rs os

private theorem one {xs : List (Input true)}
    (enter : ∀ t r, coreStep P mi s Input.register t r ↔ t = u ∧ r = .done (.values [.i32 0])) :
    returns P mi s (Input.register :: xs) t os ↔
      ∃ more, os = statusOut 0 :: more ∧ returns P mi u xs t more := by
  constructor
  · rintro ⟨_, run, obs⟩
    cases run with
    | cons head tail =>
      obtain ⟨rfl, rfl⟩ := (enter _ _).mp head
      cases obs with
      | ret report rest =>
        have value := (reports_status .initialize rfl _ _).mp report
        exact ⟨_, congrArg (· :: _) value, _, tail, rest⟩
      | trap report => cases (reports_status .initialize rfl _ _).mp report
  · rintro ⟨_, rfl, _, tail, rest⟩
    exact ⟨_, .cons ((enter _ _).mpr ⟨rfl, rfl⟩) tail,
      .ret ((reports_status .initialize rfl _ _).mpr rfl) rest⟩

private theorem again (k : Nat)
    (enter : ∀ t r, coreStep P mi s Input.register t r ↔ t = s ∧ r = .done (.values [.i32 0])) :
    returns P mi s (List.replicate k Input.register) t os ↔
      t = s ∧ os = List.replicate k (statusOut 0) := by
  induction k generalizing os with
  | zero =>
    constructor
    · rintro ⟨_, run, obs⟩; cases run; cases obs; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨[], .nil _, .nil⟩
  | succ k ih =>
    simp only [List.replicate_succ, one enter, ih]
    grind

variable {b : Bounds} {ws : Words.Table} {pages : Option Nat} {core bytes : ByteArray}
  {args : Reference.DirectLift.Root.Args} {prof : ProfileKind}

theorem initializes_iff (he : Module.emit b ws true pages = .ok core)
    (hw : wrap ws true core = .ok bytes)
    (d : Link ws true (Module.engine b ws true pages) args) (k : Nat) :
    Executes P prof bytes args (List.replicate (k + 1) Input.register) t os ↔
      t = Register.installed d.store d.inst ws.length ∧
      os = List.replicate (k + 1) (statusOut 0) := by
  have build := Module.emit_build he
  have ready := d.ready (P := P) (host := Det.noHost)
  rw [d.imports_eq he] at ready
  have count := ((Module.ready_iff build).mp ⟨_, ready⟩).length_eq
  simp only [List.length_map] at count
  obtain ⟨name, code⟩ := Register.initializer_bound (d.allocated he) count
    ((Module.build_width build).2 rfl) rfl rfl
  let installed := Register.installed d.store d.inst ws.length
  have table := d.unregistered he
  have first (t r) : coreStep P d.inst d.store Input.register t r ↔
      t = installed ∧ r = .done (.values [.i32 0]) :=
    Register.initialize_call_iff table code Module.Export.reset.expand name
  have repeatCall (t r) : coreStep P d.inst installed Input.register t r ↔
      t = installed ∧ r = .done (.values [.i32 0]) := by
    have h := Register.initialize_call_iff (P := P) (host := Det.noHost) (t := t) (reply := r)
      table.install code Module.Export.reset.expand name
    rw [table.idempotent] at h
    exact h
  rw [executes_iff hw (Module.emit_decode he) d]
  change returns P d.inst _ _ _ _ ↔ _
  simp only [List.replicate_succ, one first, again k repeatCall]
  grind

end Silmaril.Wasm.ForthEngineComponent.Proofs
