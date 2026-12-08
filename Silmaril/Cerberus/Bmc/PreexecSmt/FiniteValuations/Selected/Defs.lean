module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
public import Silmaril.Logic.BoolDomain.Defs

/-! A model-selected Boolean valuation for the exhaustive finite-valuation script.

One fresh Boolean tag cell is declared per key, after the unchanged selector/clock
declarations. Each disjunct of the union additionally tests the tag cells against
its own assignment, so a model determines the valuation it satisfies. The guard
activity and race readouts remain terms of the fixed inputs at that valuation; no
guard value, read payload, or race output is declared here. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected

open Preexec Silmaril.Logic.Smt

/-- Tag names start with `b`; every witness selector/clock name starts with `w`. -/
def tagName (j : Nat) : String := String.ofList ('b' :: Nat.toDigits 10 j)

def tagDecls (k : Nat) : List (String × Ty) := List.ofFn fun j : Fin k => (tagName j.val, .bool)

def declarations (n k : Nat) : List (String × Ty) := WitnessSmt.declarations n ++ tagDecls k

/-- The tag cell holds `b`. -/
def tagTerm {k : Nat} (j : Fin k) (b : Bool) : Term :=
  if b then .var (tagName j.val) else .app .not (.cons (.var (tagName j.val)) .nil)

def tagTerms {k : Nat} (v : Fin k → Bool) : List Term := List.ofFn fun j => tagTerm j (v j)

/-- The same ranges and complete per-valuation bodies as `FiniteValuations.script`
over `Logic.boolDomain k`, with each body guarded by its tag assignment. -/
def script {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) : Script :=
  CatSmt.script (declarations (ids p).length k)
    (WitnessSmt.ranges (ids p).length ++ [CatSmt.anyTerms ((Logic.boolDomain k).map fun v =>
      CatSmt.allTerms (tagTerms v ++ WitnessSmt.bodyTerms (m.fixed v)))])

def readBool (ρ : Model) (s : String) : Bool :=
  match ρ s with
  | .bool b => b
  | _ => false

/-- The valuation recorded by a model's tag cells. -/
def decodeTags (k : Nat) (ρ : Model) : Fin k → Bool := fun j => readBool ρ (tagName j.val)

/-- Overwrite only the tag cells of `ρ` with `v`. -/
def encodeTags {k : Nat} (ρ : Model) (v : Fin k → Bool) : Model := fun s =>
  if h : WitnessSmt.nameIndex s < k then
    if s = tagName (WitnessSmt.nameIndex s) then .bool (v ⟨_, h⟩) else ρ s
  else ρ s

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected
