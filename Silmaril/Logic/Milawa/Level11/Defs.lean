module

public import Silmaril.Logic.Milawa.RulePremises.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11

universe u v

variable {Formula : Type u}

def worldTactics : List String :=
  ["SIMPLE-CHANGE-WORLD", "E/D", "CREATE-THEORY", "RESTRICT", "UPDATE-NOEXEC", "CHEAPEN"]

def proofTactics : List String :=
  ["CLEANUP", "CONDITIONAL-EQSUBST", "CONDITIONAL-EQSUBST-ALL", "CREWRITE-ALL", "CREWRITE-FIRST",
   "ELIM-FIRST", "ELIM-ALL", "DISTRIBUTE-ALL", "FERTILIZE", "GENERALIZE-ALL", "GENERALIZE-FIRST",
   "INDUCT", "SPLIT-ALL", "SPLIT-FIRST", "UREWRITE-ALL", "UREWRITE-FIRST", "USE", "WATERFALL"]

/-- Named branches of the exported skeleton checker. The NIL initial node
is represented separately. -/
def exportedTactic (name : String) : Bool :=
  worldTactics.contains name || proofTactics.contains name

/-- Goal vectors in source history order, with the newest vector at the root. -/
inductive GoalHistory (Formula : Type u) where
  | initial (goals : List Formula)
  | step (tacticName : String) (goals : List Formula) (older : GoalHistory Formula)

def GoalHistory.current : GoalHistory Formula → List Formula
  | .initial goals | .step _ goals _ => goals

def GoalHistory.original : GoalHistory Formula → List Formula
  | .initial goals => goals
  | .step _ _ older => older.original

/-- The outer goal checks of `TACTIC.COMPILE-SKELETON-OKP`. Raw skeleton shape,
step and environment checks are performed before using this projection. -/
def GoalHistory.matchesAppeal [DecidableEq Formula] (history : GoalHistory Formula)
    (conclusion : Formula) (children : List Formula) : Bool :=
  decide (conclusion ∈ history.original ∧ children = history.current)

def GoalHistory.worldOnly [DecidableEq Formula] : GoalHistory Formula → Bool
  | .initial _ => true
  | .step name goals older =>
    worldTactics.contains name && decide (goals = older.current) && older.worldOnly

/-- The low builder leaves proofs untouched at world-only steps. This witness
walks those steps backwards, checking equality of the whole ordered goal vector
at each edge. World updates and their extras are checked separately. -/
def GoalHistory.reuseWorldGoals [DecidableEq Formula] {Proof : Formula → Type v} :
    (history : GoalHistory Formula) →
      ProofList Proof history.current → Option (ProofList Proof history.original)
  | .initial _, proofs => some proofs
  | .step name goals older, proofs =>
    if worldTactics.contains name then
      if h : goals = older.current then older.reuseWorldGoals (h ▸ proofs)
      else none
    else none

/-- The high builder selects one original goal. The witness can be taken from
the reconstructed ordered proof list, including when a formula occurs twice. -/
def GoalHistory.reuseWorldConclusion [DecidableEq Formula] {Proof : Formula → Type v}
    (history : GoalHistory Formula) (claim : Formula) (proofs : ProofList Proof history.current) :
    Option (Proof claim) :=
  match history.reuseWorldGoals proofs with
  | some witnesses => witnesses.find claim
  | none => none

end Silmaril.Milawa.Level11
