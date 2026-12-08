module

public import Silmaril.Wasm.V1.SOS.HostStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

def before : Store Unit := { funcs := [.host ⟨[], []⟩ ()] }
/-- A visibly reached store change, including on trap. -/
def after : Store Unit := { before with globals := [⟨.int .i32 9, .var⟩] }
def exactHost (out : HostOutcome Func Unit) : HostSemantics Unit :=
  fun _ _ args got => args = [] ∧ got = out

theorem deterministic_fixture (out : HostOutcome Func Unit) (r : Result) (s : Store Unit) :
    Instantiation (exactHost out) before sourceModule [.func ⟨0⟩] s (instanceFor ⟨0⟩) r ↔
      (.returned s r : HostOutcome Func Unit) = out := by
  rw [instantiation_iff _ _ _ _ () rfl]
  simp [exactHost]

example : Instantiation (exactHost (.returned after (.values []))) before sourceModule
    [.func ⟨0⟩] after (instanceFor ⟨0⟩) (.values []) :=
  (deterministic_fixture _ _ _).mpr rfl
example : Instantiation (exactHost (.returned after .trap)) before sourceModule
    [.func ⟨0⟩] after (instanceFor ⟨0⟩) .trap := (deterministic_fixture _ _ _).mpr rfl
example : after.globals = [⟨.int .i32 9, .var⟩] := rfl
-- Raw native rules do not enforce a host's declared result type at return.
example : Instantiation (exactHost (.returned after (.values [.int .i32 9]))) before sourceModule
    [.func ⟨0⟩] after (instanceFor ⟨0⟩) (.values [.int .i32 9]) :=
  (deterministic_fixture _ _ _).mpr rfl
example : InstantiationDiverges (exactHost .diverged) before sourceModule [.func ⟨0⟩] :=
  (instantiation_diverges_iff _ _ _ () rfl).mpr ⟨rfl, rfl⟩
example : ¬ InstantiationDiverges (exactHost (.returned after .trap)) before sourceModule [.func ⟨0⟩] := by
  rw [instantiation_diverges_iff _ _ _ () rfl]
  simp [exactHost]

example {r : Result} {s : Store Unit} :
    ¬ Instantiation (fun _ _ _ _ => False) before sourceModule [.func ⟨0⟩] s (instanceFor ⟨0⟩) r := by
  rw [instantiation_iff _ _ _ _ () rfl]; simp
example : FamilyInversion.Terminal (fun _ _ _ _ => False) (initial before ⟨0⟩) :=
  (blocked_iff _ _ _ () rfl).mpr (fun _ h => h)
example : ¬ Diverges (fun _ _ _ _ => False) (initial before ⟨0⟩) := by
  rw [divergence_iff _ _ _ () rfl]; simp

-- Nondeterministic value return, trap with changed store, and divergence can coexist.
def mixed : HostSemantics Unit := fun _ _ args out => args = [] ∧
  (out = .returned before (.values []) ∨ out = .returned after .trap ∨ out = .diverged)
example : Instantiation mixed before sourceModule [.func ⟨0⟩] after (instanceFor ⟨0⟩) .trap :=
  (instantiation_iff _ _ _ _ () rfl _ _).mpr ⟨rfl, rfl, .inr (.inl rfl)⟩
example : Instantiation mixed before sourceModule [.func ⟨0⟩] before (instanceFor ⟨0⟩) (.values []) :=
  (instantiation_iff _ _ _ _ () rfl _ _).mpr ⟨rfl, rfl, .inl rfl⟩
example : InstantiationDiverges mixed before sourceModule [.func ⟨0⟩] :=
  (instantiation_diverges_iff _ _ _ () rfl).mpr ⟨rfl, .inr (.inr rfl)⟩

example : NopFamily.StepsN mixed 3 (initial before ⟨0⟩) (finished after ⟨0⟩ .trap) :=
  delayed_trace mixed before after ⟨0⟩ () rfl .trap ⟨rfl, .inr (.inl rfl)⟩
    ⟨rfl, .inr (.inr rfl)⟩ 2

-- Native import matching rejects absent/out-of-bounds/wrong-type/wrong-kind imports.
example : ¬ ImportsMatch before sourceModule [] := by
  intro h; have he := h.length; simp [sourceModule] at he
example : prepare? before sourceModule [] = none := rfl
example : ¬ ImportsMatch before sourceModule [.func ⟨1⟩] := by
  rw [imports_iff]; simp [before]
example : ¬ ImportsMatch ({ funcs := [.host ⟨[.int .i32], []⟩ ()] } : Store Unit)
    sourceModule [.func ⟨0⟩] := by
  rw [imports_iff]; simp [FuncInst.type]
example : ¬ ImportsMatch before sourceModule [.table ⟨0⟩] := by
  intro h
  cases h
  rename_i hh _
  obtain ⟨et, ht, he⟩ := hh
  have ht' : et = .func ⟨[], []⟩ := by simpa [sourceModule, Validation.importType?, Idx.toNat] using ht.symm
  subst et
  cases he
-- prepare? alone intentionally does not enforce import matching.
example : prepare? before sourceModule [.func ⟨1⟩] = some (prepared before ⟨1⟩) := prepare_exact _ _
example {H : Type} (s : Store H) (a : FuncAddr) :
    ((prepared s a).store, (prepared s a).module.funcs, (prepared s a).start) =
      (s, [a], [.invoke a]) := rfl

example : (run (some (.returned after .trap)) 0 .invoke).2 = .fuelLimit := rfl
example : run (some (.returned after .trap)) 1 .invoke = (.complete after .trap, .fuelLimit) := rfl
example : run (some (.returned after .trap)) 2 .invoke = (.complete after .trap, .trapped) := rfl
example : run (some (.returned after (.values []))) 2 .invoke =
    (.complete after (.values []), .returned) := rfl
example : run (H := Unit) none 1 .invoke = (.invoke, .noResponse) := rfl
example : run (H := Unit) (some .diverged) 5 .invoke = (.invoke, .fuelLimit) := rfl
example : ReplyMatches (exactHost (.returned after .trap)) () before (some (.returned after .trap)) := ⟨rfl, rfl⟩
example : ReplyMatches (fun _ _ _ _ => False) () before none := fun _ h => h
example : NopFamily.run 3 7 .invoke = (.done, .returned) := rfl
example : TrapStart.run 3 8 .invoke = (.done, .trapped) := rfl

#print axioms valid
#print axioms imports_iff
#print axioms prepare_exact
#print axioms allocation_exact
#print axioms finished_no_step
#print axioms step_iff
#print axioms returned_trace
#print axioms delayed_trace
#print axioms result_iff
#print axioms instantiation_iff
#print axioms divergence_iff
#print axioms blocked_iff
#print axioms instantiation_diverges_iff
#print axioms run_sound
end Silmaril.Wasm.V1.SOS.HostStart
