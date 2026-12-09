module

public import Silmaril.Wasm.V1.SOS.CallerStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

#print axioms pure_frame_label
#print axioms pure_label_result
#print axioms pure_frame_result

def before : Store Unit := { funcs := [.host ⟨[], []⟩ ()] }
def allocated : Store Unit := (prepared before ⟨0⟩).store
def after : Store Unit := { allocated with globals := [⟨.int .i32 9, .var⟩] }
def exactHost (input : Store Unit) (out : HostOutcome Func Unit) : HostSemantics Unit :=
  fun _ s args got => s = input ∧ args = [] ∧ got = out

theorem deterministic_fixture (out : HostOutcome Func Unit) (r : Result) (t : Store Unit) :
    Instantiation (exactHost allocated out) before sourceModule [.func ⟨0⟩] t (instanceFor before ⟨0⟩) r ↔
      (.returned t r : HostOutcome Func Unit) = out ∧ VoidResult r := by
  rw [instantiation_iff _ _ _ _ () rfl]
  simp [exactHost, allocated]

example : Instantiation (exactHost allocated (.returned after (.values []))) before sourceModule
    [.func ⟨0⟩] after (instanceFor before ⟨0⟩) (.values []) :=
  (deterministic_fixture _ _ _).mpr ⟨rfl, rfl⟩
example : Instantiation (exactHost allocated (.returned after .trap)) before sourceModule
    [.func ⟨0⟩] after (instanceFor before ⟨0⟩) .trap := (deterministic_fixture _ _ _).mpr ⟨rfl, trivial⟩
example : NopFamily.StepsN (exactHost allocated (.returned after .trap)) 5
    (config before ⟨0⟩ .invoke) (config before ⟨0⟩ (.done after .trap)) :=
  trace _ _ _ _ () rfl _ ⟨rfl, rfl, rfl⟩ trivial
example : after.globals = [⟨.int .i32 9, .var⟩] := rfl
example : allocated.funcs.length = 2 := rfl
example : (prepared before ⟨0⟩).module.funcs = [⟨0⟩, ⟨1⟩] := rfl
example : allocated.tables = before.tables ∧ allocated.memories = before.memories ∧
    allocated.globals = before.globals := ⟨rfl, rfl, rfl⟩

-- The host is actually reached in allocated, not pre-instantiation, store.
example (r : Result) (t : Store Unit) :
    ¬ Instantiation (exactHost before (.returned after .trap)) before sourceModule
      [.func ⟨0⟩] t (instanceFor before ⟨0⟩) r := by
  rw [instantiation_iff _ _ _ _ () rfl]
  rintro ⟨_, hh, _⟩
  have hl := congrArg (fun s : Store Unit => s.funcs.length) hh.1
  contradiction

-- Minimal shape contract admits changed stores, nondeterminism and divergence.
def mixed : HostSemantics Unit := fun _ s args out => s = allocated ∧ args = [] ∧
  (out = .returned after (.values []) ∨ out = .returned ({} : Store Unit) .trap ∨ out = .diverged)
example : ReturnsVoid mixed () allocated := by
  intro t r hh
  rcases hh.2.2 with he | he | he
  · cases he; rfl
  · cases he; trivial
  · cases he
example : Instantiation mixed before sourceModule [.func ⟨0⟩] after (instanceFor before ⟨0⟩) (.values []) :=
  (instantiation_iff _ _ _ _ () rfl _ _).mpr ⟨rfl, ⟨rfl, rfl, .inl rfl⟩, rfl⟩
-- Destructive store change still transports exactly: extension is not a native premise.
example : Instantiation mixed before sourceModule [.func ⟨0⟩] ({} : Store Unit)
    (instanceFor before ⟨0⟩) .trap :=
  (instantiation_iff _ _ _ _ () rfl _ _).mpr ⟨rfl, ⟨rfl, rfl, .inr (.inl rfl)⟩, trivial⟩
example : ¬ ReturnsPost mixed () allocated (fun t => allocated.funcs.length ≤ t.funcs.length) := by
  intro hp
  have hn := hp {} .trap ⟨rfl, rfl, .inr (.inl rfl)⟩
  contradiction
example : InstantiationDiverges mixed before sourceModule [.func ⟨0⟩] :=
  (instantiation_diverges_iff _ _ _ () rfl).mpr ⟨rfl, rfl, .inr (.inr rfl)⟩
example : ReturnsPost (exactHost allocated (.returned after .trap)) () allocated (fun t => t = after) := by
  intro t r hh
  cases hh.2.2
  rfl

example : ReturnsVoid (fun _ _ _ _ => False) () allocated := fun _ _ hh => hh.elim
example : Instantiation (exactHost allocated (.returned after .trap)) before sourceModule
    [.func ⟨0⟩] after (instanceFor before ⟨0⟩) .trap ∧ after.globals = [⟨.int .i32 9, .var⟩] := by
  have hv : ReturnsVoid (exactHost allocated (.returned after .trap)) () allocated := by
    intro t r hh
    cases hh.2.2
    trivial
  let Post := fun t : Store Unit => t.globals = [⟨.int .i32 9, .var⟩]
  have hp : ReturnsPost (exactHost allocated (.returned after .trap)) () allocated Post := by
    intro t r hh
    cases hh.2.2
    rfl
  have hi := (post_instantiation_iff _ before after ⟨0⟩ () rfl hv Post hp _ .trap).mpr
    ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  exact ⟨hi, ((post_instantiation_iff _ before after ⟨0⟩ () rfl hv Post hp _ .trap).mp hi).2.2⟩

-- A raw non-void response reaches native frame blocking, not a spurious trap/value result.
def badResult : Result := .values [.int .i32 9]
example : NopFamily.StepsN (exactHost allocated (.returned after badResult)) 4
    (config before ⟨0⟩ .invoke) (config before ⟨0⟩ (.frameResult after badResult)) :=
  unsupported_trace _ _ _ _ () rfl _ ⟨rfl, rfl, rfl⟩
example : FamilyInversion.Terminal (exactHost allocated (.returned after badResult))
    (config before ⟨0⟩ (.frameResult after badResult)) :=
  (frame_terminal_iff _ _ _ _ _).mpr (by simp [badResult, VoidResult])
example : ¬ ReturnsVoid (exactHost allocated (.returned after badResult)) () allocated := by
  intro hv
  have hh := hv after badResult ⟨rfl, rfl, rfl⟩
  simp [badResult, VoidResult] at hh
example (t : Store Unit) (r : Result) :
    ¬ Instantiation (exactHost allocated (.returned after badResult)) before sourceModule
      [.func ⟨0⟩] t (instanceFor before ⟨0⟩) r := by
  rw [deterministic_fixture]
  rintro ⟨he, hv⟩
  cases he
  simp [badResult, VoidResult] at hv
example : ¬ Diverges (exactHost allocated (.returned after badResult)) (config before ⟨0⟩ .invoke) := by
  rw [divergence_iff _ _ _ () rfl]
  simp [exactHost]

example : FamilyInversion.Terminal (fun _ _ _ _ => False) (config before ⟨0⟩ .host) :=
  (parked_blocked_iff _ _ _ () rfl).mpr (fun _ h => h)
example : Steps (fun _ _ _ _ => False) (config before ⟨0⟩ .invoke) (config before ⟨0⟩ .host) :=
  run_sound _ _ _ () rfl none (fun _ h => h) 2 .invoke
example : ¬ InstantiationDiverges (fun _ _ _ _ => False) before sourceModule [.func ⟨0⟩] := by
  rw [instantiation_diverges_iff _ _ _ () rfl]; simp
example (t : Store Unit) (r : Result) :
    ¬ Instantiation (fun _ _ _ _ => False) before sourceModule [.func ⟨0⟩] t (instanceFor before ⟨0⟩) r := by
  rw [instantiation_iff _ _ _ _ () rfl]; simp
example : ¬ ImportsMatch before sourceModule [.func ⟨1⟩] := by rw [imports_iff]; simp [before]
example : prepare? before sourceModule [] = none := rfl

example : run (some (.returned after .trap)) 2 .invoke = (.host, .fuelLimit) := rfl
example : run (some (.returned after .trap)) 3 .invoke = (.labelResult after .trap, .fuelLimit) := rfl
example : run (some (.returned after .trap)) 4 .invoke = (.frameResult after .trap, .fuelLimit) := rfl
example : run (some (.returned after .trap)) 5 .invoke = (.done after .trap, .fuelLimit) := rfl
example : run (some (.returned after .trap)) 6 .invoke = (.done after .trap, .trapped) := rfl
example : run (some (.returned after (.values []))) 6 .invoke = (.done after (.values []), .returned) := rfl
example : run (some (.returned after badResult)) 5 .invoke = (.frameResult after badResult, .blockedArity) := rfl
example : run (H := Unit) none 2 .invoke = (.host, .fuelLimit) := rfl
example : run (H := Unit) none 3 .invoke = (.host, .noResponse) := rfl
example : run (H := Unit) (some .diverged) 9 .invoke = (.host, .fuelLimit) := rfl
example : NopFamily.run 3 7 .invoke = (.done, .returned) := rfl
example : TrapStart.run 3 8 .invoke = (.done, .trapped) := rfl

#print axioms valid
#print axioms imports_iff
#print axioms prepare_exact
#print axioms index_resolution
#print axioms distinct
#print axioms imported_lookup
#print axioms defined_lookup
#print axioms parked_step_iff
#print axioms trace
#print axioms instantiation_iff
#print axioms post_instantiation_iff
#print axioms parked_blocked_iff
#print axioms frame_terminal_iff
#print axioms divergence_iff
#print axioms instantiation_diverges_iff
#print axioms raw_terminal_cases
#print axioms terminal_cases_of_void
#print axioms unsupported_trace
#print axioms contract_iff
#print axioms run_sound
end Silmaril.Wasm.V1.SOS.CallerStart
