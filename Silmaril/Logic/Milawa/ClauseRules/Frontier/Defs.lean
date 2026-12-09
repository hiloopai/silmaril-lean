module

public import Silmaril.Logic.Milawa.ClauseRules.Defs

/-! Ordered clause computations from the Level 6 and Level 7 source. -/

@[expose] public section

namespace Silmaril.Milawa.ClauseRules

open Builders

def notTerm (term : Term) : Term := .call "NOT" (.cons term .nil)

def negativeGuts : Term → Option Term
  | .call "NOT" (.cons a .nil)
  | .call "IF" (.cons a (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "T")) .nil)))
  | .call "EQUAL" (.cons (.quote (.symbol "NIL")) (.cons a .nil))
  | .call "EQUAL" (.cons a (.cons (.quote (.symbol "NIL")) .nil))
  | .call "IFF" (.cons (.quote (.symbol "NIL")) (.cons a .nil))
  | .call "IFF" (.cons a (.cons (.quote (.symbol "NIL")) .nil)) => some a
  | _ => none

def ifParts : Term → Option (Term × Term × Term)
  | .call "IF" (.cons a (.cons b (.cons c .nil))) => some (a, b, c)
  | _ => none

def complement : Term → Term
  | .call "NOT" (.cons a .nil) => a
  | a => notTerm a

def obvious (term : Term) : Bool :=
  match negativeGuts term with
  | some gut => decide (gut = nilTerm)
  | none =>
    match term with
    | .quote value => decide (value ≠ Object.nil)
    | _ => false

def absurdLiteral (term : Term) : Bool :=
  match negativeGuts term with
  | some (.quote value) => decide (value ≠ Object.nil)
  | some _ => false
  | none => decide (term = nilTerm)

def trivialBranch (a b : Term) (rest done : List Term) : Bool :=
  obvious a || obvious b || decide (complement a = b) ||
    rest.contains (complement a) || done.contains (complement a) ||
    rest.contains (complement b) || done.contains (complement b)

inductive SplitStep where
  | advance (todo done : List Term)
  | branch (a b c d : Term) (rest done : List Term)

def splitStep (head : Term) (rest done : List Term) : SplitStep :=
  match negativeGuts head with
  | some gut =>
    match negativeGuts gut with
    | some inner => .advance (inner :: rest) done
    | none =>
      match ifParts gut with
      | some (a, b, c) => .branch (notTerm a) (notTerm b) a (notTerm c) rest done
      | none => .advance rest (notTerm gut :: done)
  | none =>
    match ifParts head with
    | some (a, b, c) => .branch (notTerm a) b a c rest done
    | none => .advance rest (head :: done)

def splitWeight : Term → Nat
  | .call "NOT" (.cons a .nil) => 1 + splitWeight a
  | .call "IF" (.cons a (.cons b (.cons c .nil))) =>
    1 + splitWeight a + splitWeight b + splitWeight c
  | .call "EQUAL" (.cons a (.cons b .nil)) | .call "IFF" (.cons a (.cons b .nil)) =>
    1 + splitWeight a + splitWeight b
  | _ => 1

def todoWeight : List Term → Nat
  | [] => 0
  | a :: rest => splitWeight a + todoWeight rest

private theorem splitWeight_pos (a : Term) : 0 < splitWeight a := by
  unfold splitWeight
  split <;> omega

private theorem negativeWeight {head gut : Term} (h : negativeGuts head = some gut) :
    splitWeight gut < splitWeight head := by
  unfold negativeGuts at h
  split at h <;> first | contradiction | (simp only [Option.some.injEq] at h; subst gut)
  all_goals simp only [splitWeight] <;> omega

private theorem ifParts_eq {term a b c : Term} (h : ifParts term = some (a, b, c)) :
    term = ifTerm a b c := by
  unfold ifParts at h
  split at h
  · cases h
    rfl
  · contradiction

public theorem splitStep_decreases (head : Term) (rest done : List Term) :
    match splitStep head rest done with
    | .advance nextTodo _ => todoWeight nextTodo < todoWeight (head :: rest)
    | .branch a b c d tail _ =>
      todoWeight (a :: b :: tail) < todoWeight (head :: rest) ∧
      todoWeight (c :: d :: tail) < todoWeight (head :: rest) := by
  have positive := splitWeight_pos head
  cases hg : negativeGuts head with
  | some gut =>
    have smaller := negativeWeight hg
    cases hi : negativeGuts gut with
    | some inner =>
      have innerSmaller := negativeWeight hi
      simp only [splitStep, hg, hi, todoWeight]
      omega
    | none =>
      cases hs : ifParts gut with
      | none =>
        simp only [splitStep, hg, hi, hs, todoWeight]
        omega
      | some parts =>
        obtain ⟨a, b, c⟩ := parts
        have pb := splitWeight_pos b
        have pc := splitWeight_pos c
        have w : splitWeight gut = 1 + splitWeight a + splitWeight b + splitWeight c := by
          rw [ifParts_eq hs]
          rfl
        simp only [splitStep, hg, hi, hs, todoWeight, notTerm, splitWeight]
        constructor <;> omega
  | none =>
    cases hs : ifParts head with
    | none =>
      simp only [splitStep, hg, hs, todoWeight]
      omega
    | some parts =>
      obtain ⟨a, b, c⟩ := parts
      have pc := splitWeight_pos c
      have w : splitWeight head = 1 + splitWeight a + splitWeight b + splitWeight c := by
        rw [ifParts_eq hs]
        rfl
      simp only [splitStep, hg, hs, todoWeight, notTerm, splitWeight]
      constructor <;> omega

/-- The unlimited and limited frontiers share a decreasing work-list weight.
A zero limited budget returns reverse-append before inspecting todo. -/
def splitFrontier (limit : Option Nat) (todo done : List Term) : List (List Term) :=
  if limit = some 0 then [done.reverse ++ todo]
  else match todo with
  | [] => [done]
  | head :: rest =>
    match _step : splitStep head rest done with
    | .advance todo nextDone => splitFrontier limit todo nextDone
    | .branch a b c d tail nextDone =>
      match trivialBranch a b tail nextDone, trivialBranch c d tail nextDone with
      | true, true => []
      | true, false => splitFrontier limit (c :: d :: tail) nextDone
      | false, true => splitFrontier limit (a :: b :: tail) nextDone
      | false, false =>
        let branchLimit := limit.map Nat.pred
        (splitFrontier branchLimit (a :: b :: tail) nextDone).reverse ++
          splitFrontier branchLimit (c :: d :: tail) nextDone
termination_by todoWeight todo
decreasing_by
  all_goals
    have decrease := splitStep_decreases head rest done
    rw [_step] at decrease
    first | exact decrease | exact decrease.1 | exact decrease.2

def TermsOK (ctx : Context) (terms : List Term) : Prop :=
  ∀ t ∈ terms, TermOK ctx t

def ClauseDerives (ctx : Context) (terms : List Term) : Prop :=
  ∃ f, clauseFormula terms = some f ∧ Level1.Derives ctx f

def frontierFormulas (clauses : List (List Term)) : Option (List Formula) :=
  clauses.mapM clauseFormula

def splitGuard (ctx : Context) (actual : Formula) (children : List Formula)
    (clause : List Term) (residuals : List (List Term)) : Bool :=
  clause.all (fun t => t.wellFormed ctx.hasArity (fun _ => true)) &&
    decide (clauseFormula clause = some actual) &&
    decide (frontierFormulas residuals = some children)

structure LimitedExtras where
  clause : List Term
  limit : Nat

/-- Staged typed local guard for SIMPLE-SPLIT-BLDR. -/
def simpleSplitCheck (ctx : Context) (method : String) (actual : Formula)
    (children : List Formula) (extras : Option (List Term)) : Bool :=
  method == "CLAUSE.SIMPLE-SPLIT-BLDR" &&
    extras.any (fun clause => splitGuard ctx actual children clause (splitFrontier none clause []))

/-- Staged typed local guard for SIMPLE-LIMSPLIT-BLDR. -/
def simpleLimsplitCheck (ctx : Context) (method : String) (actual : Formula)
    (children : List Formula) (extras : Option LimitedExtras) : Bool :=
  method == "CLAUSE.SIMPLE-LIMSPLIT-BLDR" &&
    extras.any (fun e =>
      splitGuard ctx actual children e.clause (splitFrontier (some e.limit) e.clause []))

def normalize (term : Term) : Term :=
  match _outer : negativeGuts term with
  | none => term
  | some gut =>
    match _inner : negativeGuts gut with
    | none => notTerm gut
    | some inner => normalize inner
termination_by splitWeight term
decreasing_by exact Nat.lt_trans (negativeWeight _inner) (negativeWeight _outer)

def hasComplement : List Term → Bool
  | [] => false
  | a :: rest => rest.contains (complement a) || hasComplement rest

def removeDuplicateLiterals : List Term → List Term
  | [] => []
  | a :: rest =>
    if rest.contains a then removeDuplicateLiterals rest else a :: removeDuplicateLiterals rest

def isSubset (smaller larger : List Term) : Bool := smaller.all larger.contains

def removeSupersets : List (List Term) → List (List Term) → List (List Term)
  | [], kept => kept.reverse
  | clause :: rest, kept =>
    if rest.any (fun other => isSubset other clause) ||
        kept.any (fun other => isSubset other clause) then
      removeSupersets rest kept
    else
      removeSupersets rest (clause :: kept)

/-- The ordered clause component of the cleaner, with raw-frontier restoration
if deleting absurd literals produces an empty survivor. -/
def cleanFrontier (frontier : List (List Term)) : List (List Term) :=
  let normalized := frontier.map (List.map normalize)
  let kept := normalized.filter (fun clause => !(clause.any obvious || hasComplement clause))
  let trimmed := kept.map (List.filter (fun term => !absurdLiteral term))
  if trimmed.any List.isEmpty then frontier
  else removeSupersets (trimmed.map removeDuplicateLiterals) []

end Silmaril.Milawa.ClauseRules
