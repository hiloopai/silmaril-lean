module

public import Silmaril.SSA.RVSDG.ActionScript.Imports.Defs
public import Silmaril.Semantics.Rust.RustBelt.Defs

/-! # Imports for RustBelt's sequential Cell fragment -/

@[expose] public section

namespace Silmaril.Languages.Rust.PaperImports.RustBelt

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.SSA.RVSDG.ActionScript.Imports (Adapter)

inductive Name where
  | read
  | get
  | set
  | write
  deriving DecidableEq, Repr

def Operand : Name → Type
  | .read | .get => Handle
  | .set | .write => Handle × Word

/-- Read and get retain their distinct interface checks. Direct shared writes
are candidate calls whose interpretation delegates rejection to the model. -/
def adapter : Adapter Action State Observation Fault where
  Name := Name
  Operand := Operand
  encode
    | ⟨handle, .read⟩ => ⟨.read, handle⟩
    | ⟨handle, .get⟩ => ⟨.get, handle⟩
    | ⟨handle, .set value⟩ => ⟨.set, (handle, value)⟩
    | ⟨handle, .write value⟩ => ⟨.write, (handle, value)⟩
  decode
    | .read, handle => ⟨handle, .read⟩
    | .get, handle => ⟨handle, .get⟩
    | .set, (handle, value) => ⟨handle, .set value⟩
    | .write, (handle, value) => ⟨handle, .write value⟩
  decode_encode
    | ⟨_, .read⟩ | ⟨_, .get⟩ | ⟨_, .set _⟩ | ⟨_, .write _⟩ => rfl
  step := step

end Silmaril.Languages.Rust.PaperImports.RustBelt
