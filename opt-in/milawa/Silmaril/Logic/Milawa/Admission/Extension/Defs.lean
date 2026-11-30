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

/-- The stronger freshness needed to change a function interpretation. A raw state
can contain prior formulas that mention a name even before its arity is active. A
preinstalled protected definition is eligible only with identical raw source. -/
def DefineEvent.freshSignature (event : DefineEvent) (state : State) : Bool :=
  (state.context.arities.lookup event.name).isNone &&
  !(state.definitions.lookup event.name).any (· != .function event.formals event.rawBody) &&
  (baseFunctions.lookup event.name).isNone &&
  event.name != "ORDP" && event.name != "ORD<" &&
  state.context.axioms.all (fun formula => !formula.mentions event.name) &&
  state.context.theorems.all (fun formula => !formula.mentions event.name)

def DefineEvent.freshNonrecursive (event : DefineEvent) (state : State) : Bool :=
  event.freshSignature state && !event.body.mentions event.name

/-- Override just the declared signature. Other arities of the same name keep their values. -/
def DefineEvent.assign (event : DefineEvent) (run : List Object → Object)
    (prior : Interpretation) : Interpretation :=
  fun name values =>
    if name = event.name ∧ values.length = event.formals.length then run values
    else prior name values

/-- Evaluate a nonrecursive body in the old interpretation. -/
def DefineEvent.extend (event : DefineEvent) (prior : Interpretation) : Interpretation :=
  event.assign (fun values => event.body.eval prior (bindValues event.formals values)) prior

/-- The model invariant used by the opt-in prefix driver. -/
def State.ValidModel (state : State) (interpret : Interpretation) : Prop :=
  state.context.Valid interpret ∧ interpret.BaseCompatible ∧ interpret.OrdinalCompatible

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
