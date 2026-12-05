module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Defs
public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace.Correctness
import Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace.Pairs
import Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedGuardReadout

open Core Core.Dynamics CoreAdapter CoreVariadic Preexec PreexecCat InitializedPointers

variable {a : Type} {file : Program} {fuel : Nat} {results : ReadCells} {env : Env}
  {e : E Codec.wireModel a} {rows : List (Visit a)}

/-- Recover the ordered lexical environments from an ID readout, with the
same program, fuel and cells. In particular this applies directly to the
`Collects` proof of `InitializedModelReadout.extract_readout` with decoded cells. -/
theorem Trace.of_collects {q : Path} {chosen : List ActionId}
    (h : Collects file fuel results env q e chosen) :
    ∃ visits, Trace file fuel results env q e visits ∧ visits.map (fun row => pathId row.1.1) = chosen :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace.of_collects h

theorem Trace.unique {q : Path} {other : List (Visit a)}
    (h : Trace file fuel results env q e rows) (h' : Trace file fuel results env q e other) : rows = other :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.collects_unique h h'

/-- A visited action is an actual source occurrence. Its recorded environment
is the incoming one extended only by matches from that occurrence's scope. -/
theorem Trace.local_bindings (h : Trace file fuel results env [] e rows) (row : Visit a) (hm : row ∈ rows) :
    row.1 ∈ occurrences [] e ∧ ∃ bs, row.2 = extendEnv bs env ∧ InitializedPointerEnv.LocalBindings e row.1 bs :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace.local_bindings h row hm

/-- A visited immediate right action of a source sequence has the sequence's
actual store syntax and a left visit in the same trace. The two recorded
scopes are related by that sequence's actual result binding. -/
theorem Trace.direct_pair {root q : Path} (h : Trace file fuel results env root e rows) {pat : Pattern Sym}
    {lann rann : List Annot} {load store : PolarizedAction Codec.wireModel a BaseType Sym}
    (hs : (q, pat, .mk lann (.action load), .mk rann (.action store)) ∈ DirectScalarCandidate.sequenceSites root e)
    (right : Visit a) (hr : right ∈ rows) (he : right.1.1 = child q 1) :
    right.1.2 = store ∧ ∃ before, ((child q 0, load), before) ∈ rows ∧
      sequenceEnv results q before pat = some right.2 :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace.direct_pair h hs right hr he

/-- Run the actual symbol address operand in the recorded lexical scope after
erasing its type annotation. The result is the full constructor that gave
this occurrence's projected scalar site and span. No action is executed. -/
theorem Trace.projected_pointer {σ : Type} {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
    {keys : CoreDirectData.InputKeys} {p : InitializedCandidate.Profile σ param input keys e} {t : TargetInt}
    (h : Trace file fuel results env [] e rows) (c : Projection p (InitializedPointerEnv.snapshot env) t)
    (obs : WitnessInputs p) (row : Visit a) (hm : row ∈ rows) (ptr : Sym)
    (hp : operand row.1.2 = some (.load ptr) ∨ operand row.1.2 = some (.store ptr)) :
    ∃ (i : Vertex p.body.metadata.preexec) (ann : List Annot) (fields : ObjectFields),
      (occurrences [] e)[i.val]? = some row.1 ∧
      pointerExpr row.1.2 = some (.mk ann (.object .pointer) (.sym ptr)) ∧
      c.cells i = .memory fields ∧
      (c.inputs obs).span i = ⟨fields.address, ⟨fields.address.index + ((t.bytes : Int) - 1)⟩⟩ ∧
      (c.inputs obs).sites i = some ⟨.int, fields.address.index, t.lo, t.hi⟩ ∧
      ∀ depth, evalUpdate ∅ (depth + 1) file (.mk ann () (.sym ptr)) row.2 =
        .ok (.object (.pointer (.allocated fields.provenance fields.address.index))) :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace.projected_pointer h c obs row hm ptr hp

end Silmaril.Cerberus.Bmc.InitializedGuardReadout
