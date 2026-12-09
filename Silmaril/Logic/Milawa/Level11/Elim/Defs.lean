module

public import Silmaril.Logic.Milawa.Level11.Goals.Replacement

@[expose] public section

namespace Silmaril.Milawa.Level11.Elim

inductive Variant where
  | first | all
  deriving DecidableEq, Repr

/-- The ordered source `elim.namesp` alist. Lookups take the first matching entry. -/
abbrev Names := List (String × List String)

def namesOk (names : Names) : Bool :=
  names.all fun (key, candidates) => variableName key && candidates.all variableName

def destructorVar (fn : String) : Arguments → Option String
  | .cons (.var name) .nil =>
      if (fn == "CAR" || fn == "CDR") && variableName name then some name else none
  | _ => none

mutual
  /-- Scan ordinary calls in source order. The source skips applied lambdas entirely. -/
  def destructed : Term → List String
    | .call fn args =>
        match destructorVar fn args with
        | some name => [name]
        | none => destructedArgs args
    | _ => []

  def destructedArgs : Arguments → List String
    | .nil => []
    | .cons term tail => destructed term ++ destructedArgs tail
end

def backup : Term → Option String
  | .call "NOT" (.cons (.call "CONSP" (.cons (.var name) _)) .nil) =>
      if variableName name then some name else none
  | _ => none

/-- The maximal occurrence count wins. Ties keep the first occurrence. -/
def chooseVar (clause : Clause) : Option String :=
  let vars := clause.flatMap destructed
  match vars with
  | [] => clause.findSome? backup
  | first :: rest =>
      some (rest.foldl (fun best name => if vars.count best < vars.count name then name else best) first)

mutual
  def freeVars : Term → List String
    | .var name => [name]
    | .quote _ => []
    | .call _ args | .lambda _ _ args => freeVarsArgs args

  def freeVarsArgs : Arguments → List String
    | .nil => []
    | .cons term tail => freeVars term ++ freeVarsArgs tail
end

/-- Milawa `remove-duplicates` keeps the last occurrence of each name. -/
def deduplicate : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then deduplicate xs else x :: deduplicate xs

def freshPair (forbidden candidates : List String) : Option (String × String) :=
  match deduplicate (candidates.filter fun name => !forbidden.contains name) with
  | a :: d :: _ => some (a, d)
  | _ => none

def pickFresh (name : String) (forbidden : List String) (names : Names) :
    Option (String × String) :=
  ((names.lookup name).bind (freshPair forbidden)).orElse fun () =>
    (names.lookup "UNPREFERRED").bind (freshPair forbidden)

structure Selection where
  name : String
  carName : String
  cdrName : String
  deriving DecidableEq, Repr

def select (names : Names) (clause : Clause) : Option Selection := do
  let name ← chooseVar clause
  let (a, d) ← pickFresh name (clause.flatMap freeVars) names
  return ⟨name, a, d⟩

def consTerm (a d : Term) : Term := .call "CONS" (.cons a (.cons d .nil))

def applicability (selection : Selection) (clause : Clause) : Clause :=
  unary "CONSP" (.var selection.name) :: clause

def generalized (selection : Selection) (clause : Clause) : Clause :=
  clause.map (replaceTerm (.var selection.name)
    (consTerm (.var selection.carName) (.var selection.cdrName)))

def clauseGoals (names : Names) (clause : Clause) : Goals :=
  match select names clause with
  | none => [clause]
  | some selection => [applicability selection clause, generalized selection clause]

/-- FIRST uses only the old head. ALL concatenates one or two goals per old
clause in order. The clause number in ACL2 affects only diagnostic output. -/
def nextGoals (variant : Variant) (names : Names) (old : Goals) : Option Goals :=
  match variant, old with
  | .first, [] => none
  | .first, head :: tail => some (clauseGoals names head ++ tail)
  | .all, _ => some (old.flatMap (clauseGoals names))

/-- The ALL tactic runner extends the skeleton only on actual progress. The
FIRST runner accepts any nonempty old vector because its clause result always
has one or two goals. The source guards use `nextGoals` directly. -/
def run (variant : Variant) (names : Names) (old : Goals) : Option Goals := do
  let current ← nextGoals variant names old
  if variant == .all && current.length == old.length then none else some current

def shapeOk (variant : Variant) (names : Names) (old current : Goals) : Bool :=
  namesOk names && nextGoals variant names old == some current

def sourceStepOk (ctx : Context) (variant : Variant) (names : Names) (old current : Goals) : Bool :=
  shapeOk variant names old current && goalsOk ctx old && goalsOk ctx current

end Silmaril.Milawa.Level11.Elim
