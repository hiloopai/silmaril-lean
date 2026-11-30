module

public import Silmaril.Logic.Milawa.Admission.Defs

@[expose] public section

namespace Silmaril.Milawa

mutual
  /-- Occurrences in calls, including lambda bodies and actuals. Quoted symbols are data. -/
  def Term.mentions (name : String) : Term → Bool
    | .var _ | .quote _ => false
    | .call target args => target == name || args.mentions name
    | .lambdaApp _ body args => body.mentions name || args.mentions name

  def Arguments.mentions (name : String) : Arguments → Bool
    | .nil => false
    | .cons head tail => head.mentions name || tail.mentions name
end

def Formula.mentions (name : String) : Formula → Bool
  | .pequal lhs rhs => lhs.mentions name || rhs.mentions name
  | .pnot arg => arg.mentions name
  | .por lhs rhs => lhs.mentions name || rhs.mentions name

namespace Admission

/-- The prior logical language and stored formulas must omit the new name, even
when its runtime key was preinstalled. Any existing key must match exactly. -/
def State.freshSignature (state : State) (name : String) (key : DefinitionKey) : Bool :=
  (state.context.arities.lookup name).isNone &&
  !(state.definitions.lookup name).any (· != key) &&
  (baseFunctions.lookup name).isNone &&
  name != "ORDP" && name != "ORD<" &&
  state.context.axioms.all (fun formula => !formula.mentions name) &&
  state.context.theorems.all (fun formula => !formula.mentions name)

def DefineEvent.freshSignature (event : DefineEvent) (state : State) : Bool :=
  state.freshSignature event.name (.function event.formals event.rawBody)

def DefineEvent.freshNonrecursive (event : DefineEvent) (state : State) : Bool :=
  event.freshSignature state && !event.body.mentions event.name

/-- Override just the declared signature. Other arities of the same name keep their values. -/
def assignSignature (name : String) (arity : Nat) (run : List Object → Object)
    (prior : Interpretation) : Interpretation :=
  fun target values =>
    if target = name ∧ values.length = arity then run values else prior target values

def DefineEvent.assign (event : DefineEvent) (run : List Object → Object)
    (prior : Interpretation) : Interpretation :=
  assignSignature event.name event.formals.length run prior

/-- Evaluate a nonrecursive body in the old interpretation. -/
def DefineEvent.extend (event : DefineEvent) (prior : Interpretation) : Interpretation :=
  event.assign (fun values => event.body.eval prior (bindValues event.formals values)) prior

/-- Validity of the theory and agreement with the standalone primitive and ordinal operations. -/
def State.ValidModel (state : State) (interpret : Interpretation) : Prop :=
  state.context.Valid interpret ∧ interpret.BaseCompatible ∧ interpret.OrdinalCompatible

/-- The replay carries this proposition and erases its interpretation with the proof. -/
def State.HasModel (state : State) : Prop :=
  ∃ interpret, state.ValidModel interpret

/-- Admission with a model update for the nonrecursive profile. An already-present
equation can be retained with the same interpretation, as for the seed's NOT. -/
def Event.admitNonrecursive (event : Event) (state : State) (prior : Interpretation) :
    Except String (State × Interpretation) := do
  let next ← event.admit state
  match event with
  | .verify _ => return (next, prior)
  | .define defn =>
    if defn.equation ∈ state.context.axioms then return (next, prior)
    else if defn.freshNonrecursive state then return (next, defn.extend prior)
    else throw "DEFINE outside the model extension profile"
  | .skolem _ => throw "SKOLEM outside the model extension profile"

end Admission
end Silmaril.Milawa
