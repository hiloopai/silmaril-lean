module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational

open Core Core.Dynamics Core.MemoryTrace GlobalScalarInit Silmaril.Logic.Smt

variable (p : Profile Unit) (file : Program) (labels : Labels) (m : Mem.Concrete.State)

/-- The entry control uses the existing erasure of the entire typed expression. -/
theorem erase_eq : TypedBranch.erase 3 p.source.expr = some (erased p) :=
  (Option.some_get _).symm

/-- Evaluate a symbolic Boolean guard and take the corresponding continuation
under an arbitrary caller stack. No memory label occurs in this prefix. -/
theorem select (env : Env) (stack : List Frame) (flag : Sym) (ann : List Annot)
    (yes no : EE) (b : Bool) (hf : env.lookup flag = some (boolean b)) :
    Local file labels false
      ⟨.effectExpr (.mk [] (.if_ (.mk ann () (.sym flag)) yes no)) env, stack, m⟩ []
      ⟨.effectExpr (if b then yes else no) env, stack, m⟩ :=
  Proofs.select file labels m env stack flag ann yes no b hf

/-- Split the true arm at the actual primitive under the given caller.
Guard and operand evaluation are silent and reach the same initialized memory. -/
theorem loadWith (env : Env) (stack : List Frame)
    (hf : env.lookup p.flag = some (boolean true))
    (hp : env.lookup p.ptr = some (.object (.pointer (.allocated p.input.allocation p.input.base.index))))
    (slot : Slot p m) :
    let ready := (IntSlot.Op.read.ready p.input.allocation p.input.base.index [] stack).at m
    Local file labels false ⟨.effectExpr (erased p) env, stack, m⟩ [] ready ∧
    MemoryTrace.Step file labels false ready (some "Load")
      (resultAt p true p.input.specifiedInteger m stack) ∧
    Slot p {m with lastUsed := some p.input.allocation} :=
  Proofs.loadWith p file labels m env stack hf hp slot

/-- Execute inside a caller. Only the two live lookups matter. False
requires neither a pointer nor a slot. True retains the access annotation
above the original stack, including its nearest exclusion token. -/
theorem runWith (env : Env) (stack : List Frame) (b : Bool)
    (hf : env.lookup p.flag = some (boolean b))
    (read : b = true → env.lookup p.ptr =
      some (.object (.pointer (.allocated p.input.allocation p.input.base.index))) ∧ Slot p m) :
    Run file labels ⟨.effectExpr (erased p) env, stack, m⟩
      (if b then ["Load"] else []) (resultAt p b p.input.specifiedInteger m stack) :=
  Proofs.runWith p file labels m env stack b hf read

/-- The source guard, type literal and pointer reference reach the actual
load primitive with the original memory. No slot validity is needed yet. -/
theorem ready : Local file labels false (entry p true m) []
    ((IntSlot.Op.read.ready p.input.allocation p.input.base.index [] []).at m) :=
  Proofs.ready p file labels m

/-- Execute the read and return its specified integer and read annotation.
Only the last-used allocation is updated, and the slot remains initialized. -/
theorem active (slot : Slot p m) :
    Run file labels (entry p true m) ["Load"] (result p true p.input.specifiedInteger m) ∧
    Slot p {m with lastUsed := some p.input.allocation} :=
  Proofs.active p file labels m slot

/-- The pure alternative evaluates to its literal unspecified result, even
with no live slot. The entire original memory and empty stack are restored. -/
theorem inactive : Run file labels (entry p false m) [] ⟨.value (.loaded (.unspecified intTy)), [], m⟩ :=
  Proofs.inactive p file labels m

/-- For every matching tagged model, the active candidate observation equals
the operational result. On false the observation is unused. The slot premise
is external to the model and is needed only for true. -/
theorem agreement {z : Int} {b : Bool} {ρ : Model} (hm : p.atInput z b ρ)
    (slot : b = true → Slot p m) :
    (∃ hr : @WitnessSmt.InRange 2 ρ, Initialized.Outcome p z b ρ (WitnessSmt.decode ρ hr)) ∧
    Run file labels (entry p b m) (if b then ["Load"] else []) (result p b z m) :=
  Proofs.agreement p file labels m hm slot

/-- One matching model with the lexical read, decoded RF and clocks, and a
concrete one-load run. At width four both generated spans cover exactly
the bytes of the read. No procedure startup or file installation is assumed. -/
theorem active_witness (slot : Slot p m) (width : p.target.bytes = 4) :
    (∀ i : Fin 2, p.spans i = ⟨p.input.base, ⟨p.input.base.index + 3⟩⟩) ∧
    ∃ ρ, p.atInput p.input.specifiedInteger true ρ ∧ SourceFacts p file 1 true ρ ∧
      ∃ hr : @WitnessSmt.InRange 2 ρ, WitnessSmt.decode ρ hr = choices ∧
        Initialized.Outcome p p.input.specifiedInteger true ρ (WitnessSmt.decode ρ hr) ∧
        Run file labels (entry p true m) ["Load"] (result p true p.input.specifiedInteger m) :=
  Proofs.active_witness p file labels m slot width

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational
