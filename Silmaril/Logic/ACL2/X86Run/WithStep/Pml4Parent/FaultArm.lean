module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Pdpt

@[expose] public section

/-!
The pinned PML4 parent's fault arm, the FAULT-FLG non-NIL branch kept as `Pdpt.faultRaw`.

The #7398 `Pml4Returns.Source.fault` binds VAL and X86 to MV-NTH 1 and 2 of MV and then
applies exactly `Pdpt.faultRaw`. In the parent the fault binder binds VAL and X86 instead.
`bridge` is #7398's binder as a frame; `fault_source` checks the raw equality, and
`faultArm_eval_bridge` moves the arm from the parent's eighteen-slot scope to that binder's
five-slot scope. The present, accessed, set-accessed and write calls stay explicit.
-/

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultArm

open Standard Object Translated

/-- The #7398 fault binder's formals. -/
def bridgeFormals : List Name := [⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]

/-- MV-NTH 1 and 2 of MV, then ENTRY, P-ENTRY-ADDR and MARKING-VIEW?. -/
def bridgeActuals : RawArgs := RawArgs.ofList [
  .call ⟨"ACL2", "MV-NTH"⟩ (RawArgs.ofList [.quote (.integer 1), .var ⟨"ACL2", "MV"⟩]),
  .call ⟨"ACL2", "MV-NTH"⟩ (RawArgs.ofList [.quote (.integer 2), .var ⟨"ACL2", "MV"⟩]),
  .var ⟨"X86ISA", "ENTRY"⟩, .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩, .var ⟨"X86ISA", "MARKING-VIEW?"⟩]

/-- The pinned #7398 fault source is its MV binder applied around the parent's fault arm. -/
theorem fault_source : Pml4Returns.Source.fault = .lambda bridgeFormals Pdpt.faultRaw bridgeActuals := rfl

variable (calls : Pml4Walk.Calls)

def bridge : Frame (signature calls) Pml4Returns.Source.faultFormals bridgeFormals :=
  Frame.ofRaw _ _ _ bridgeActuals (by decide) (by rfl) (by rfl)

/-- The parent's fault arm lowered in the #7398 binder's scope. -/
def bridged : Term (signature calls) bridgeFormals := Term.ofRaw _ _ Pdpt.faultRaw (by rfl)

theorem bridge_source : ((bridge calls).close (bridged calls)).raw = Pml4Returns.Source.fault := rfl

/-- MV binder: VAL and X86 are MV-NTH 1 and 2 of MV; the other slots are carried. -/
theorem bridge_enter (entry address marking result : Object) :
    (bridge calls).enter (interpretation calls) ![entry, address, marking, result] =
      ![(integer 1).mvNth result, (integer 2).mvNth result, entry, address, marking] := by
  rfl

attribute [local irreducible] mvNth equal in
/-- In the #7398 binder's scope the fault arm builds the PAGE-FAULT return. -/
theorem bridged_eval (val state entry address marking : Object) :
    (bridged calls).eval (interpretation calls) ![val, state, entry, address, marking] =
      .ofList [Pml4Returns.pageFault, val,
        if (if marking = nil then nil else (calls.present entry).equal (integer 1)) = nil then state
        else Pml4Returns.markAccessed (Pml4Walk.returnCalls calls) address entry state] := rfl

/-- The closed #7398 binder evaluates to the #7398 `faultReturn` projection. -/
theorem bridge_eval (entry address marking result : Object) :
    ((bridge calls).close (bridged calls)).eval (interpretation calls) ![entry, address, marking, result] =
      Pml4Returns.faultReturn (Pml4Walk.returnCalls calls) entry address marking result := by
  have : ((bridge calls).close (bridged calls)).eval (interpretation calls) ![entry, address, marking, result] =
      (bridged calls).eval (interpretation calls)
        ((bridge calls).enter (interpretation calls) ![entry, address, marking, result]) := rfl
  rw [this, bridge_enter, bridged_eval]
  rfl

/-! Slots of `Pdpt.faultScope`: 0 FAULT-FLG, 1 VAL, 2 X86, 3 LIN-ADDR, 4 U/S-ALL, 5 R/W-ALL,
6 X/D-ALL, 7 WP, 8 SMEP, 9 SMAP, 10 AC, 11 NXE, 12 IMPLICIT-SUPERVISOR-ACCESS, 13 R-W-X,
14 CPL, 15 P-ENTRY-ADDR, 16 ENTRY, 17 MARKING-VIEW?. -/

/-- Scope transport: the arm reads only VAL, X86, ENTRY, P-ENTRY-ADDR and MARKING-VIEW?. -/
theorem faultArm_eval_bridge (env : Fin 18 → Object) :
    (Pdpt.faultArm calls).eval (interpretation calls) env =
      (bridged calls).eval (interpretation calls) ![env 1, env 2, env 16, env 15, env 17] := by
  rfl

/-- If VAL and X86 are MV-NTH 1 and 2 of a result, the pinned fault arm is #7398's `faultReturn`. -/
theorem faultArm_eval (env : Fin 18 → Object) (result : Object)
    (val : env 1 = (integer 1).mvNth result) (state : env 2 = (integer 2).mvNth result) :
    (Pdpt.faultArm calls).eval (interpretation calls) env =
      Pml4Returns.faultReturn (Pml4Walk.returnCalls calls) (env 16) (env 15) (env 17) result := by
  rw [faultArm_eval_bridge, bridged_eval, val, state]
  rfl

/-- With a non-NIL fault flag, the post-fault continuation takes the pinned fault arm. -/
theorem continuation_eval_of_fault (env : Fin 18 → Object) (result : Object) (flag : env 0 ≠ nil)
    (val : env 1 = (integer 1).mvNth result) (state : env 2 = (integer 2).mvNth result) :
    (Pdpt.continuation calls).eval (interpretation calls) env =
      Pml4Returns.faultReturn (Pml4Walk.returnCalls calls) (env 16) (env 15) (env 17) result := by
  rw [Pdpt.continuation_eval, ite_eq_right flag, faultArm_eval calls env result val state]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultArm
