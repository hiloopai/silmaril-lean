module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Budget.Thms
public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Hoare.Control

/-! # Invariants for every execution of the emitted Wasm loops -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
open Core Logic.Hoare Numerics Validation

variable {H : Type} {P : Profile} {host : HostSemantics H} {mode : Corr}
variable {s : Store H} {mod : ModuleInst} {step : FuncIdx} {addr : Nat}
variable {ready : Store H → Prop} {call : Store H → Store H → Result → Prop}

/-- Any execution from the current store and remaining budget extends
to an execution from the original store and budget. -/
private def Extends (call : Store H → Store H → Result → Prop)
    (budget : Option Nat) (s : Store H) (left : Option Nat) (t : Store H) : Prop :=
  ∀ {k u r}, Executes call left k t u r → ∃ n, Executes call budget n s u r

theorem drive (bind : StepBinding ready mod step addr)
    (valid : FSpecValid P host addr (stepSpec ready call)) (hs : ready s) :
    HWP P host s (Frame.forCall mod [] [i32]) (expression (driveBody step))
      (fun t _ => runnerPost call none s t) := by
  let f := Frame.forCall mod [] [i32]
  let I := fun t g (vs : List Val) => vs = [] ∧ g = f ∧ ready t ∧ Extends call none s none t
  refine HWP.loop (us := []) (vs := []) (Inv := I) (t₁ := []) (t₂ := [Ty.i32])
    (fun _ _ _ _ => rfl) (fun _ _ _ h => congrArg List.length h.1) ?_
    ⟨rfl, rfl, hs, fun h => ⟨_, h⟩⟩
  rintro t _ _ ⟨rfl, rfl, ht, extend⟩
  refine poll_wp (mode := .part) (f := f) bind valid ht (show 0 < 1 by decide) ?_ ?_ ?_ ?_
  · intro u hz hu
    exact ⟨[], [], rfl, rfl, rfl, rfl, hu, fun h => extend (.more hz h)⟩
  · intro u x hr hn
    exact ⟨x, rfl, extend (.stop (fuel := none) hr (.code hn))⟩
  · exact fun _ hr => extend (.stop (fuel := none) hr .trap)
  · exact fun _ a hr => extend (.stop (fuel := none) hr (.throw a))

private abbrev frame (mod : ModuleInst) (x : BitVec 32) :=
  Frame.forCall mod [.i32 x] [i32]

private def counter (f : Frame) : Nat :=
  match f.local? ⟨0⟩ with
  | some (some (.num ⟨.int .i32, x⟩)) => x.toNat
  | _ => 0

theorem run (bind : StepBinding ready mod step addr)
    (valid : Valid mode P host addr (stepSpec ready call)) (hs : ready s) (fuel : BitVec 32) :
    Wp mode P host s (Frame.forCall mod [.i32 fuel] [i32]) (expression (runBody step))
      (fun t _ => runnerPost call (some fuel.toNat) s t) := by
  let I := fun t g (vs : List Val) => vs = [] ∧ ∃ x, g = frame mod x ∧ ready t ∧
    Extends call (some fuel.toNat) s (some x.toNat) t
  refine loop_wp (I := I) (V := fun _ g _ => counter g)
    ⟨rfl, fuel, rfl, hs, fun h => ⟨_, h⟩⟩ (fun _ _ _ h => h.1) ?_
  rintro t _ _ ⟨rfl, x, rfl, ht, extend⟩
  apply Wp.localGet (us := []) (v := .i32 x) rfl
  apply guard_wp
  · intro hn
    have hp := fuel_pred hn
    rw [hp] at extend
    apply Wp.localGet (us := []) (v := .i32 x) rfl
    apply Wp.intBinOp (us := []) (t := .i32) (z := (x - 1 : BitVec 32)) rfl
    apply Wp.localSet (us := []) (v := .i32 (x - 1))
    · exact (show 0 < 2 by decide)
    refine poll_wp (f := frame mod (x - 1)) bind valid ht (show 1 < 2 by decide) ?_ ?_ ?_ ?_
    · intro u hz hu
      refine ⟨[], [], rfl, rfl, ⟨rfl, x - 1, rfl, hu, fun h => extend (.more hz h)⟩, ?_⟩
      change (x - 1).toNat < x.toNat
      omega
    · intro u y hr hy
      exact ⟨y, rfl, extend (.stop (fuel := some (x - 1).toNat) hr (.code hy))⟩
    · exact fun _ hr => extend (.stop (fuel := some (x - 1).toNat) hr .trap)
    · exact fun _ a hr => extend (.stop (fuel := some (x - 1).toNat) hr (.throw a))
  · rintro rfl
    exact Wp.of_vals (vs := [.i32 0]) ⟨0, rfl, extend .pause⟩

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
