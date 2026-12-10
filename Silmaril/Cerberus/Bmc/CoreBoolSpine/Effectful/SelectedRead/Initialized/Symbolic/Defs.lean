module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic

open Preexec PreexecSmt.FiniteValuations Silmaril.Logic.Smt

def readName : String := "reader_result"
def extra : List (String × Ty) := Selected.tagDecls 1 ++ [(readName, .int)]
def declarations : List (String × Ty) := WitnessSmt.declarations 2 ++ extra

/-- Only the active read is observable. The raw integer cell remains sorted
on false but is unconstrained. The Boolean tag is pinned on both branches. -/
def observed (ρ : Model) : Option Int :=
  if Selected.decodeTags 1 ρ 0 then some (WitnessSmt.readInt ρ readName) else none

/-- The initializer payload comes from the parameter row. The sole load
uses the declared integer, independently of any extraction model. -/
def inputs (row : ScalarParamInit.Row) (active : Fin 2 → Bool) : CoreCopySmt.Inputs 2 where
  active i := .bool (active i)
  readPresent i := .bool (i == 1)
  storePresent i := .bool (i == 0)
  readResult _ := .var readName
  storePayload i := CoreCopySmt.integer (if i = 0 then row.input.specifiedInteger else 0)

def assertions (row : ScalarParamInit.Row) (sites : ScalarRfSmt.Sites 2) (b : Bool)
    (x : WitnessSmt.Fixed 2) : List Term :=
  Selected.tagTerm (0 : Fin 1) b ::
    (WitnessSmt.assertions (ScalarRfSmt.gateFixed sites x) ++
     ScalarRfSmt.rfAssertions sites x (inputs row x.active))

variable (p : Profile Unit) (b : Bool)

/-- Compile the actual scoped conditional and parameter. Check the two
generated vertices and their spans before emitting the per-input script. -/
def compile : Option Script := do
  let g ← ScalarParamInit.generate (parameter p.binder) p.input (bindings [p.flag]) p.source.expr deps
  if h : (ids g.preexec).length = 2 then
    let m ← PreexecSmt.Located.metadata (p := g.preexec) (g.event (fun _ => 0))
      (fun i => p.spans (Fin.cast h i))
      ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩
    let x := cast (congrArg WitnessSmt.Fixed h) (m.fixed (fun _ => b))
    return CatSmt.script declarations (assertions g.row p.sites b x)
  else none

/-- Normal form of the successful compilation, with the same roles and
locations as the initialized profile. The input bit selects the fixed block. -/
def query : Script :=
  CatSmt.script declarations (assertions p.generated.row p.sites b (p.structural.fixed fun _ => b))

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic
