module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Normalize
public import Silmaril.Logic.Milawa.Level11.Goals.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11

/-- Nonempty clause with all terms checked under one arity table. -/
inductive ArityClause (ctx : Context) where
  | single (term : ArityTerm ctx)
  | cons (head : ArityTerm ctx) (tail : ArityClause ctx)

namespace ArityClause

variable {ctx : Context}

def terms : ArityClause ctx → Clause
  | .single term => [term.val]
  | .cons head tail => head.val :: tail.terms

def formula : ArityClause ctx → ArityFormula ctx
  | .single term => Bridge.sign true term
  | .cons head tail => .disj (Bridge.sign true head) tail.formula

theorem formula_eq (c : ArityClause ctx) : clauseFormula c.terms = some c.formula.val := by
  induction c with
  | single term => rfl
  | cons head tail ih =>
    cases tail <;> simp [terms, formula, clauseFormula, Level1.disjoin,
      ArityFormula.disj, Bridge.sign, literal, ArityFormula.neg, ArityFormula.eq, Bridge.n,
      ArityTerm.quote] at ih ⊢ <;> assumption

def ofTerms (head : Term) (tail : Clause)
    (ok : (head :: tail).all (termAt ctx) = true) : ArityClause ctx :=
  match tail with
  | [] => .single ⟨head, (Bool.and_eq_true_iff.mp ok).1⟩
  | next :: rest =>
    let checked := Bool.and_eq_true_iff.mp ok
    .cons ⟨head, checked.1⟩ (ofTerms next rest checked.2)

theorem ofTerms_eq (head : Term) (tail : Clause)
    (ok : (head :: tail).all (termAt ctx) = true) : (ofTerms head tail ok).terms = head :: tail := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih => simp [ofTerms, terms, ih]

local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

def memberImplies (a : ArityTerm ctx) (c : ArityClause ctx) (inClause : a.val ∈ c.terms) :
    Proof (¬ᶠ(Bridge.sign true a) ∨ᶠ c.formula) :=
  match c with
  | .single term => by
    have eq : a = term := Subtype.ext (List.mem_singleton.mp inClause)
    subst term
    exact Proof.schema (Bridge.sign true a)
  | .cons head tail =>
    if first : a.val = head.val then by
      have eq : a = head := Subtype.ext first
      subst head
      exact Proof.underRight tail.formula (Proof.schema (Bridge.sign true a))
    else
      have inTail : a.val ∈ tail.terms := by
        rcases List.mem_cons.mp inClause with eq | member
        · exact False.elim (first eq)
        · exact member
      Proof.underLeft (Bridge.sign true head) (memberImplies a tail inTail)

def subsetImplies (source target : ArityClause ctx) (subset : source.terms ⊆ target.terms) :
    Proof (¬ᶠsource.formula ∨ᶠ target.formula) :=
  match source with
  | .single term => memberImplies term target (subset (by exact List.mem_cons_self))
  | .cons head tail =>
    Proof.mergeImplications (memberImplies head target (subset List.mem_cons_self))
      (subsetImplies tail target (fun _ member => subset (List.mem_cons_of_mem _ member)))

def weaken (source target : ArityClause ctx) (subset : source.terms ⊆ target.terms)
    (proof : Proof source.formula) : Proof target.formula :=
  Proof.mp proof (subsetImplies source target subset)

structure Normalized (original : ArityClause ctx) where
  clause : ArityClause ctx
  exactTerms : clause.terms = original.terms.map (normalizeNots false)
  transport : Proof (¬ᶠclause.formula ∨ᶠ original.formula)

def normalize (env : Bridge.CleanupEnv ctx) (original : ArityClause ctx) :
    Normalized original :=
  match original with
  | .single term =>
    let norm := Bridge.normalizeProof env term
    ⟨.single norm.term, by simp [terms, norm.exactTerm], norm.transport⟩
  | .cons head tail =>
    let normHead := Bridge.normalizeProof env head
    let normTail := normalize env tail
    let headIn := Proof.underRight tail.formula (Proof.schema (Bridge.sign true head))
    let tailIn := Proof.underLeft (Bridge.sign true head) (Proof.schema tail.formula)
    ⟨.cons normHead.term normTail.clause, by simp [terms, normHead.exactTerm, normTail.exactTerms],
      Proof.mergeImplications (Proof.implyTrans normHead.transport headIn)
        (Proof.implyTrans normTail.transport tailIn)⟩

end ArityClause
end Silmaril.Milawa.Level11
