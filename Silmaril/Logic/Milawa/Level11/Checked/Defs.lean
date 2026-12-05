module

public import Silmaril.Logic.Milawa.Level11.Goals.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11

abbrev ArityTerm (ctx : Context) := {term : Term // termAt ctx term = true}

abbrev ArityFormula (ctx : Context) := {f : Formula // f.wellFormed ctx.hasArity = true}

structure CheckedAppeal (ctx : Context) (claim : Formula) where
  appeal : Level1.Appeal
  claim_eq : appeal.claim = claim
  checked : appeal.checkTree ctx = true

abbrev Proof {ctx : Context} (f : ArityFormula ctx) := CheckedAppeal ctx f.val

def ArityTerm.quote (ctx : Context) (value : Object) : ArityTerm ctx :=
  ⟨.quote value, rfl⟩

def ArityTerm.call1 {ctx : Context} (fn : String) (named : functionName fn = true)
    (arity : ctx.hasArity fn 1 = true) (a : ArityTerm ctx) : ArityTerm ctx :=
  ⟨.call fn (.cons a.val .nil), by simpa [termAt, Term.wellFormed, Arguments.length,
    Arguments.wellFormed, named, arity] using a.property⟩

def ArityTerm.call2 {ctx : Context} (fn : String) (named : functionName fn = true)
    (arity : ctx.hasArity fn 2 = true) (a b : ArityTerm ctx) : ArityTerm ctx :=
  ⟨.call fn (.cons a.val (.cons b.val .nil)), by
    have ha := a.property
    have hb := b.property
    simp [termAt, Term.wellFormed, Arguments.length, Arguments.wellFormed, named, arity] at ha hb ⊢
    exact ⟨ha, hb⟩⟩

def ArityTerm.call3 {ctx : Context} (fn : String) (named : functionName fn = true)
    (arity : ctx.hasArity fn 3 = true) (a b c : ArityTerm ctx) : ArityTerm ctx :=
  ⟨.call fn (.cons a.val (.cons b.val (.cons c.val .nil))), by
    have ha := a.property
    have hb := b.property
    have hc := c.property
    simp [termAt, Term.wellFormed, Arguments.length, Arguments.wellFormed, named, arity] at ha hb hc ⊢
    exact ⟨ha, hb, hc⟩⟩

def ArityFormula.eq {ctx : Context} (a b : ArityTerm ctx) : ArityFormula ctx :=
  ⟨.pequal a.val b.val, Bool.and_eq_true_iff.mpr ⟨a.property, b.property⟩⟩

def ArityFormula.neg {ctx : Context} (a : ArityFormula ctx) : ArityFormula ctx :=
  ⟨.pnot a.val, a.property⟩

def ArityFormula.disj {ctx : Context} (a b : ArityFormula ctx) : ArityFormula ctx :=
  ⟨.por a.val b.val, Bool.and_eq_true_iff.mpr ⟨a.property, b.property⟩⟩

/-- Use an actual Level 1 rule leaf in the supplied context. -/
def CheckedAppeal.leaf {ctx : Context} (method : Level1.Method) (f : Formula)
    (checked : Level1.step ctx method f [] .none = true) : CheckedAppeal ctx f :=
  ⟨.node method f [] .none, rfl, by simpa [Level1.Appeal.checkTree, Level1.Appeal.checkForest]⟩

def CheckedAppeal.unary {ctx : Context} {f : Formula} (proof : CheckedAppeal ctx f)
    (method : Level1.Method) (claim : Formula) (extras : Level1.Extras)
    (checked : Level1.step ctx method claim [f] extras = true) : CheckedAppeal ctx claim :=
  ⟨.node method claim [proof.appeal] extras, rfl,
    by simpa [Level1.Appeal.checkTree, Level1.Appeal.checkForest, proof.claim_eq, proof.checked]⟩

def CheckedAppeal.binary {ctx : Context} {f g : Formula} (left : CheckedAppeal ctx f)
    (right : CheckedAppeal ctx g) (method : Level1.Method) (claim : Formula)
    (checked : Level1.step ctx method claim [f, g] .none = true) : CheckedAppeal ctx claim :=
  ⟨.node method claim [left.appeal, right.appeal] .none, rfl, by simpa
    [Level1.Appeal.checkTree, Level1.Appeal.checkForest, left.claim_eq, right.claim_eq,
      left.checked, right.checked]⟩


def CheckedAppeal.ofCheck (ctx : Context) (appeal : Level1.Appeal) :
    Option (CheckedAppeal ctx appeal.claim) :=
  if valid : appeal.checkTree ctx = true then some ⟨appeal, rfl, valid⟩ else none

def GoalVector.push {ctx : Context} {f : Formula} {clause : Clause} {goals : Goals}
    (claim : clauseFormula clause = some f) (head : CheckedAppeal ctx f)
    (tail : GoalVector ctx goals) : GoalVector ctx (clause :: goals) := by
  have tailMatches : goalFormulas goals = some (tail.proofs.map Level1.Appeal.claim) :=
    beq_iff_eq.mp tail.matchesGoals_eq
  refine ⟨head.appeal :: tail.proofs, ?_, ?_⟩
  · simp [matchesGoals, goalFormulas, claim, head.claim_eq, List.mapM_cons,
      show List.mapM clauseFormula goals = _ from tailMatches]
  · exact Bool.and_eq_true_iff.mpr ⟨head.checked, tail.checked⟩

def GoalVector.pop {ctx : Context} {f : Formula} {clause : Clause} {goals : Goals}
    (claim : clauseFormula clause = some f) (vector : GoalVector ctx (clause :: goals)) :
    CheckedAppeal ctx f × GoalVector ctx goals := by
  have matched : goalFormulas (clause :: goals) = some (vector.proofs.map Level1.Appeal.claim) :=
    beq_iff_eq.mp vector.matchesGoals_eq
  cases goalsOut : goalFormulas goals with
  | none => simp [goalFormulas, List.mapM_cons, claim,
      show List.mapM clauseFormula goals = none from goalsOut] at matched
  | some fs =>
    have goalEq : goalFormulas (clause :: goals) = some (f :: fs) := by
      simp [goalFormulas, List.mapM_cons, claim, show List.mapM clauseFormula goals = _ from goalsOut]
    rw [goalEq] at matched
    have checked := vector.checked
    cases proofs : vector.proofs with
    | nil => simp [proofs] at matched
    | cons proof tail =>
      simp [proofs] at matched
      rw [proofs] at checked
      have forest := Bool.and_eq_true_iff.mp checked
      exact ⟨⟨proof, matched.1.symm, forest.1⟩,
        ⟨tail, beq_iff_eq.mpr (goalsOut.trans (congrArg some matched.2)), forest.2⟩⟩


end Silmaril.Milawa.Level11
