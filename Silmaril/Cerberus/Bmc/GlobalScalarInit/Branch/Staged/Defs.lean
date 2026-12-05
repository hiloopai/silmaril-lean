module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged

open Silmaril.Logic.Smt
open Preexec (ThreadId)

/-- Only the three specified store slots can provide scalar values.
This is a static enumeration of payloads, not of upstream observations. -/
def writeValues (s : Shape) : List Int := ([1, 3, 4] : List (Fin Rows)).filterMap s.storePayload

/-- At most nine pairs. Each pair determines the branch condition by signed
comparison; the witness check still has to justify both values in that case. -/
def readCases (s : Shape) : List ReadValues :=
  (writeValues s).flatMap fun x => (writeValues s).map fun y => ⟨x, y⟩

abbrev Case (s : Shape) (t : ThreadId) (v : ReadValues) := WitnessSmt.Staged.Compiled (s.fixed t v)
abbrev Family (s : Shape) (t : ThreadId) (vs : List ReadValues) :=
  (v : ReadValues) → v ∈ vs → Case s t v

/-- Fail if any case cannot be compiled; do not silently omit cases.
The returned family supplies a compiled trace at every admitted pair. -/
def compileCases (s : Shape) (t : ThreadId) : (vs : List ReadValues) →
    Except CatSmt.Staged.Ordinary.Error (Family s t vs)
  | [] => .ok fun _ h => False.elim (List.not_mem_nil h)
  | v :: vs => do
    let c ← WitnessSmt.Staged.compile (s.fixed t v)
    let rest ← compileCases s t vs
    return fun u h => if hu : u = v then hu.symm ▸ c else rest u ((List.mem_cons.mp h).resolve_left hu)

def compile (s : Shape) (t : ThreadId) : Except CatSmt.Staged.Ordinary.Error (Family s t (readCases s)) :=
  compileCases s t (readCases s)

def script {s : Shape} {t : ThreadId} {v : ReadValues} (c : Case s t v) : Script :=
  WitnessSmt.Staged.script (s.fixed t v) c

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged
