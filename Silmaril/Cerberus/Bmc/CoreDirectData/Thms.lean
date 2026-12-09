module

public import Silmaril.Cerberus.Bmc.CoreDirectData.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreDirectData.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreDirectData

open Core CoreAdapter Preexec ScopedBody

variable {M : MemoryModel} {a : Type}

/-- The checker emits candidates only by the rules for actual Core occurrences. -/
theorem derive_sound (inputs : InputKeys) (p : Path) (e : TypedExpr M a) (scope : Scope Unit) (data : Edges)
    (h : derive inputs p e = some (scope, data)) : Derives inputs p e scope data :=
  Proofs.Cerberus.Bmc.CoreDirectData.derive_sound inputs p e scope data h

/-- The local source rule is independent of the allocator: reuse it with
any occurrence IDs, preserving cleanliness of the designated input keys. -/
theorem pair_taint (inputs : InputKeys) (env : Taints) (s : Sym) (x y : TypedExpr M a)
    (src dst : ActionId) (hc : Clean inputs env) (hl : Link inputs s x y) :
    sourcePair env s x y src dst = some (candidates [(src, dst)]) ∧ Clean inputs (bindLoad env s src) :=
  Proofs.Cerberus.Bmc.CoreDirectData.pair_taint inputs env s x y src dst hc hl

/-- Exact candidate lists, in traversal order, under empty incoming taint at
marked input keys. This includes candidates from inactive literal branches. -/
theorem sourceWalk_exact {inputs : InputKeys} {p : Path} {e : TypedExpr M a}
    {scope : Scope Unit} {data : Edges} (h : Derives inputs p e scope data) (env : Taints)
    (hc : Clean inputs env) : ∃ last, sourceWalk env p e = some (last, candidates data) ∧ Clean inputs last :=
  Proofs.Cerberus.Bmc.CoreDirectData.sourceWalk_exact h env hc

/-- A successful check returns precisely the modeled source-rule candidates. -/
theorem derive_exact {inputs : InputKeys} {p : Path} {e : TypedExpr M a}
    {scope : Scope Unit} {data : Edges} (h : derive inputs p e = some (scope, data)) (env : Taints)
    (hc : Clean inputs env) : ∃ last, sourceWalk env p e = some (last, candidates data) ∧ Clean inputs last :=
  sourceWalk_exact (derive_sound inputs p e scope data h) env hc

/-- Successful generation uses exactly the checked candidates, then retains
only edges in ordinary `po`. No test of endpoint activity is added here. -/
theorem generate_sound (inputs : InputKeys) (e : TypedExpr M a) (out : Preexecution Unit)
    (h : generate inputs e = some out) :
    ∃ scope data rows, Derives inputs [] e scope data ∧
      CoreActionMetadata.collect CoreOccurrenceIds.idOf (CoreActionMetadata.occurrences [] e) = some rows ∧
      CoreAdapter.lowerPreexec (scope.facts (fun p _ => CoreActionMetadata.Entries.leafAt rows p))
        e (candidates data) = .ok out ∧
      out.addr = [] ∧ out.data = data.filter out.po.contains ∧ out.ctrl = [] :=
  Proofs.Cerberus.Bmc.CoreDirectData.generate_sound inputs e out h

end Silmaril.Cerberus.Bmc.CoreDirectData
