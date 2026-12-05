module

public import Silmaril.Cerberus.Bmc.InitializedPointers.Defs
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Proofs.Cerberus.Bmc.InitializedPointers.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedPointers

open Core PreexecCat CoreVariadic

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

/-- Success requires the entire parameter pointer equation, agreement on
the plain `int` byte size, and a supported lookup at every body vertex. -/
theorem project_iff (p : InitializedCandidate.Profile σ param input keys e) (env : Snapshot) (t : TargetInt) :
    (project p env t).isSome = true ↔
      env param.binder.key = some (.objectPointer (initializerFields p.row)) ∧ t.bytes = p.row.input.byteSize ∧
        ∀ i, (atVertex p env i).isSome = true :=
  Proofs.Cerberus.Bmc.InitializedPointers.project_iff p env t

/-- The lookup is against the actual Core action operand at the matching
metadata row, not a separately supplied array of symbols or spans. -/
theorem Projection.source_operand (c : Projection p env t) (i : Vertex p.body.metadata.preexec) :
    ∃ o, (occurrences [] e)[i.val]? = some o ∧
      CoreActionMetadata.Classifies (pathId o.1) o.2 (p.body.metadata.entry i) ∧
      ∃ op, operand o.2 = some op ∧ resolve env op = some (c.cells i) :=
  Proofs.Cerberus.Bmc.InitializedPointers.source_operand c i

/-- The projected memory cell is the object-pointer lookup of the retained
symbol operand, independent of witness observations. -/
theorem Projection.memory_cell (c : Projection p env t) (i : Vertex p.body.metadata.preexec)
    (o : Occurrence M a) (ptr : Sym) (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr)) :
    ∃ fields, env ptr.key = some (.objectPointer fields) ∧ c.cells i = .memory fields :=
  Proofs.Cerberus.Bmc.InitializedPointers.memory_cell c i o ptr ho hp

/-- Evaluated `getAddr` and `getAddrMax` for the admitted load/store, and the
base/range used by the offset-zero scalar site. Provenance is retained in
`fields` but is not part of numeric SameLoc. -/
theorem Projection.evaluated_equations (c : Projection p env t) (obs : WitnessInputs p)
    (i : Vertex p.body.metadata.preexec) (o : Occurrence M a) (ptr : Sym)
    (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr)) :
    ∃ fields, env ptr.key = some (.objectPointer fields) ∧
      (c.inputs obs).span i = ⟨fields.address, ⟨fields.address.index + ((t.bytes : Int) - 1)⟩⟩ ∧
      (c.inputs obs).sites i = some ⟨.int, fields.address.index, t.lo, t.hi⟩ :=
  Proofs.Cerberus.Bmc.InitializedPointers.evaluated_equations c obs i o ptr ho hp

/-- A use of the parameter key has the initializer span and the identical
combined scalar site. This does not decide RF or imply pointer validity. -/
theorem Projection.parameter_span_site (c : Projection p env t) (obs : WitnessInputs p)
    (i : Vertex p.body.metadata.preexec) (o : Occurrence M a) (ptr : Sym)
    (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr)) (hk : ptr.key = param.binder.key) :
    (c.inputs obs).span i = p.row.span ∧
      p.sites (c.inputs obs) (p.lift i) = p.sites (c.inputs obs) p.init :=
  Proofs.Cerberus.Bmc.InitializedPointers.parameter_span_site c obs i o ptr ho hp hk

/-- The existing initialized SAT contract with projected, not independently
supplied, span/site observations. -/
theorem Projection.sat_iff (c : Projection p env t) (v : σ) (obs : WitnessInputs p)
    (s : Silmaril.Logic.Smt.Script) (hs : c.script v obs = some s) :
    s.Sat ↔ ∃ loc, p.location (c.inputs obs) = some loc ∧ ∃ w values, p.Bounded v (c.inputs obs) loc w values :=
  p.sat_iff v (c.inputs obs) s hs

end Silmaril.Cerberus.Bmc.InitializedPointers
