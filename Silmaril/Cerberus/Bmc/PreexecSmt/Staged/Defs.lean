module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Defs

/-! The staged CAT encoding of a supplied guarded Preexec at one valuation.
The selector/clock declarations and base witness clauses are those of
`Metadata.script`; only the ordinary RC11 block is staged. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.Staged

open Preexec

variable {σ : Type} {p : Preexecution σ}

/-- A successfully compiled staged trace for the fixed inputs at `v`. -/
abbrev Compiled (m : Metadata p) (v : σ) := WitnessSmt.Staged.Compiled (m.fixed v)

/-- Fails only on CAT resolver errors or stage-name collisions; it never drops a check. -/
def compile (m : Metadata p) (v : σ) : Except CatSmt.Staged.Ordinary.Error (Compiled m v) :=
  WitnessSmt.Staged.compile (m.fixed v)

def script {m : Metadata p} {v : σ} (c : Compiled m v) : Silmaril.Logic.Smt.Script :=
  WitnessSmt.Staged.script (m.fixed v) c

end Silmaril.Cerberus.Bmc.PreexecSmt.Staged
