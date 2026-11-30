module

public import Silmaril.SSA.SeaOfNodes.Diamond.MLIR.Defs
public import Silmaril.Semantics.TranslationCeiling.Defs

/-! Symbolic execution of the pure, single-branch diamond. Each path keeps
a scoped guard and a return expression over the original entry variables. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Diamond.Symbolic

open RVSDG (Tuple extend)
open RVSDG.MLIR.Graph (Expr toAssignment)

variable {Data : Type} {Op : Signature.{0, 0} Data}
variable {inputs : List (ValueSort Data)} {sigs : List (List (Ty Data))} {out : ValueSort Data}

/-- A path condition requires the guard to select this projection. The return
expression is the Phi operand at the projection's Region predecessor. -/
structure Path (Op : Signature.{0, 0} Data) (inputs : List (ValueSort Data))
    (out : ValueSort Data) where
  projection : Projection
  guard : Expr (MLIR.source Op) (dataPorts inputs).get (.value .predicate)
  result : Expr (MLIR.source Op) (dataPorts inputs).get (.value out)

/-- Retain the data producers and yield the guard and the chosen incoming value. -/
def pathTerm (g : Graph Op inputs sigs out) (p : Projection) :
    RVSDG.Term (Opcode Op) (dataPorts inputs) [] (sigs ++ []) (dataPorts [.predicate, out]) :=
  g.dataflow.lower (.ret (.cons g.predicate (.cons (g.phi.operand (g.phi.merge.slot p)) .nil)))

/-- Resolve the producer wires with the existing scoped MLIR lowering.
Path construction takes no concrete valuation. -/
def path (g : Graph Op inputs sigs out) (p : Projection) : Path Op inputs out :=
  let body := RVSDG.MLIR.Graph.lower (P := MLIR.source Op) (pathTerm g p).toGraph
  ⟨p, body (0 : Fin 2), body (1 : Fin 2)⟩

/-- The symbolic execution relation selects a path of the given graph. -/
def paths : SetRel (Graph Op inputs sigs out) (Path Op inputs out) :=
  {pair | ∃ p, pair.2 = path pair.1 p}

variable (m : Model.{0, 0, 0} Op)

/-- A valuation supplies one concrete value for each typed entry port. -/
abbrev Valuation (inputs : List (ValueSort Data)) := Tuple (Val m.value) (dataPorts inputs)

abbrev Scenario (inputs : List (ValueSort Data)) (State : Type) := Valuation m inputs × State
abbrev Result (out : ValueSort Data) (State : Type) := sortValue m.value out × State
abbrev Observation (inputs : List (ValueSort Data)) (out : ValueSort Data) (State : Type) :=
  Scenario m inputs State × Result m out State

/-- The condition and claimed return of a path at a particular valuation. -/
def Path.Matches (p : Path Op inputs out) (entry : Valuation m inputs)
    (returned : sortValue m.value out) : Prop :=
  Projection.ofBool (p.guard.denote (MLIR.model m) (toAssignment entry)).down = p.projection ∧
    p.result.denote (MLIR.model m) (toAssignment entry) = returned

instance [eq : DecidableEq (sortValue m.value out)] (p : Path Op inputs out)
    (entry : Valuation m inputs) (returned : sortValue m.value out) : Decidable (p.Matches m entry returned) := by
  unfold Path.Matches
  exact @instDecidableAnd _ _ (by infer_instance) (eq _ _)

/-- Check a proposed edge and return for the supplied graph and valuation.
The ambient state is framed separately. -/
def check [DecidableEq (sortValue m.value out)] (g : Graph Op inputs sigs out)
    (p : Projection) (entry : Valuation m inputs) (returned : sortValue m.value out) : Bool :=
  decide ((path g p).Matches m entry returned)

variable {State : Type}

/-- Concretization requires the path condition, its returned value and the frame condition. -/
def concretize : SetRel (Path Op inputs out) (Observation m inputs out State) :=
  {pair | pair.1.Matches m pair.2.1.1 pair.2.2.1 ∧ pair.2.2.2 = pair.2.1.2}

/-- The concrete ceiling uses the existing finite return relation with an ambient frame. -/
def executions : SetRel (Graph Op inputs sigs out) (Observation m inputs out State) :=
  {pair | pair.1.Returns m pair.2.1.1 pair.2.2.1 ∧ pair.2.2.2 = pair.2.1.2}

/-- Existentially hide the symbolic path while keeping the concrete call and observation. -/
def lowerBound : SetRel (Graph Op inputs sigs out) (Observation m inputs out State) :=
  paths.comp (concretize m)

/-- View an execution relation as a set of observations at a particular input. -/
def observations {A : Type*} (r : SetRel A (Observation m inputs out State))
    (a : A) (i : Scenario m inputs State) : Set (Result m out State) :=
  {o | (a, i, o) ∈ r}

end Silmaril.SSA.SeaOfNodes.Diamond.Symbolic
