module

public import Silmaril.SSA.SeaOfNodes.Diamond.Symbolic.Defs
import Silmaril.SSA.SeaOfNodes.Diamond.Thms
import Silmaril.SSA.RVSDG.MLIR.Graph.Thms
import Silmaril.SSA.RVSDG.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Diamond.Symbolic.Proofs

open RVSDG.MLIR.Graph (toAssignment)

variable {Data : Type} {Op : Signature.{0, 0} Data}
variable {inputs : List (ValueSort Data)} {sigs : List (List (Ty Data))} {out : ValueSort Data}
variable {m : Model.{0, 0, 0} Op} {State : Type}

private theorem denote_path (g : Graph Op inputs sigs out) (p : Projection)
    (entry : Valuation m inputs) :
    let locals := g.dataflow.eval m entry PUnit.unit
    let env := toAssignment entry
    (path g p).guard.denote (MLIR.model m) env = read m g.predicate entry locals ∧
      (path g p).result.denote (MLIR.model m) env =
        read m (g.phi.operand (g.phi.merge.slot p)) entry locals := by
  let term := pathTerm g p
  have denotes := RVSDG.MLIR.Graph.denote_lower (P := MLIR.source Op) m.toRVSDG term.toGraph entry
  have eval := Dataflow.lower_eval m g.dataflow
    (.ret (.cons g.predicate (.cons (g.phi.operand (g.phi.merge.slot p)) .nil))) entry PUnit.unit
  have h := (denotes.trans (RVSDG.Term.run_toGraph term m.toRVSDG entry)).trans eval
  exact ⟨congrArg (fun xs => xs.get .head) h, congrArg (fun xs => xs.get (.tail .head)) h⟩

theorem sound :
    lowerBound (inputs := inputs) (sigs := sigs) (out := out) (State := State) m ≤ executions m := by
  rintro ⟨g, ⟨entry, initial⟩, ⟨returned, final⟩⟩ ⟨w, generated, observed⟩
  change ∃ p, w = path g p at generated
  obtain ⟨p, rfl⟩ := generated
  change (path g p).Matches m entry returned ∧ final = initial at observed
  obtain ⟨matched, frame⟩ := observed
  obtain ⟨guard, result⟩ := denote_path (m := m) g p entry
  let locals := g.dataflow.eval m entry PUnit.unit
  have taken : Projection.ofBool (read m g.predicate entry locals).down = p :=
    (congrArg (fun b : sortValue m.value .predicate => Projection.ofBool b.down) guard).symm.trans matched.1
  have selected := congrArg (fun e => read m (g.phi.operand (g.phi.merge.slot e)) entry locals) taken
  exact ⟨(g.returns_iff_denote m entry returned).mpr (selected.trans (result.symm.trans matched.2)), frame⟩

open Silmaril.Semantics.TranslationCeiling (ObservationRefines SoundOn)

theorem soundOn_transport {B : Type*}
    {P R : SetRel (Graph Op inputs sigs out) B}
    {ready : Graph Op inputs sigs out → B → Scenario m inputs State → Prop}
    {target : B → Scenario m inputs State → Set (Result m out State)}
    (aligned : SoundOn P (ObservationRefines ready (observations m (executions m)) target) R) :
    SoundOn P (ObservationRefines ready (observations m (lowerBound m)) target) R := by
  intro pair accepted i enabled o witnessed
  have concrete : (pair.1, i, o) ∈ executions m := sound witnessed
  exact aligned accepted i enabled concrete

end Silmaril.SSA.SeaOfNodes.Diamond.Symbolic.Proofs
