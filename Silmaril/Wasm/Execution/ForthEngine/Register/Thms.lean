module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Initialize
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Lookup
import Silmaril.Wasm.Execution.Core.Inversion.Thms

/-! # Forth provider registration and indirect dispatch in Core -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s : Store H} {mi : ModuleInst} {f : Frame} {n i a : Nat} {b : Bool} {ty : TypeIdx}
  {vs : List Val} {rest : List Admin}

theorem initialize_forced (h : Rep s mi n b) (hf : f.module = mi) (ty : TypeIdx) :
    Forced P host ⟨s, f, expression (Register.initialize n ty).body⟩
      ⟨installed s mi n, f, [constI32 0]⟩ :=
  Proofs.initialize_forced h hf ty

/-- The only irreducible endpoint, on either the first or a subsequent initialization. -/
theorem initialize_iff (h : Rep s mi n b) (hf : f.module = mi) {dest : Config H}
    (quiet : ∀ z, ¬Step P host dest z) :
    Steps P host ⟨s, f, expression (Register.initialize n ty).body⟩ dest ↔
      dest = ⟨installed s mi n, f, [constI32 0]⟩ :=
  (initialize_forced h hf ty).ends (fun _ => Step.result_stuck (.values [.i32 0])) quiet

/-- The availability check consumes no arguments and changes neither frame nor store. -/
theorem missing_forced (h : Rep s mi n b) (hf : f.module = mi) (hi : i < n) :
    Forced P host ⟨s, f, vals vs ++ expression (missing i) ++ rest⟩
      ⟨s, f, vals vs ++ constI32 (if b then 0 else 1) :: rest⟩ :=
  Proofs.missing_forced h hf hi

/-- A successful cast resolves to the original imported function. All
arguments and the entire continuation are available to the reference call. -/
theorem call_forced (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n) (ha : mi.funcs[i]? = some a)
    (cast : RefOk s (.func a) (mi.instRef ⟨true, .typeIdx ty⟩)) :
    Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .ref (.func a) :: .plain (.callRef ty) :: rest⟩ :=
  Proofs.call_forced h hf hi ha cast

theorem mismatch_forced (h : Rep s mi n true) (hf : f.module = mi) (hi : i < n) (ha : mi.funcs[i]? = some a)
    (cast : ¬ RefOk s (.func a) (mi.instRef ⟨true, .typeIdx ty⟩)) :
    Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .trap :: .plain (.callRef ty) :: rest⟩ :=
  Proofs.mismatch_forced h hf hi ha cast

/-- A raw call skips the availability check. With a fresh slot, either
the cast or the call of a null reference traps. -/
theorem null_forced (h : Rep s mi n false) (hf : f.module = mi) (hi : i < n) :
    ∃ suffix, Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .trap :: suffix⟩ :=
  Proofs.null_forced h hf hi

/-- The bound on the raw index excludes wraparound in the i32 literal. -/
theorem outOfBounds_forced (h : Rep s mi n b) (hf : f.module = mi) (hi : n ≤ i) (fits : i < 2 ^ 32) :
    ∃ suffix, Forced P host ⟨s, f, vals vs ++ expression (callCode i ty) ++ rest⟩
      ⟨s, f, vals vs ++ .trap :: suffix⟩ :=
  Proofs.outOfBounds_forced h hf hi fits

end Silmaril.Wasm.Execution.ForthEngine.Register
