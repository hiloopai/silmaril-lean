module

public import Silmaril.Proofs.Logic.Milawa.Level11.Fertilize.Replacement
public import Silmaril.Logic.Milawa.Level11.Cleanup.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11.Fertilize.Proofs

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context} {p : ArityFormula ctx}

/-- A changed term implies the old clause under the common disjunct. -/
def literalImplication (env : TransportFacts ctx) {x y : Term} (eq : TermEquality p x y)
    (whole : ArityClause ctx) (mem : x ∈ whole.terms) :
    Proof (¬ᶠ(lit eq.right) ∨ᶠ p ∨ᶠ whole.formula) :=
  let rule := substituteIntoNotEqual env eq.right Bridge.n eq.left
  let pivot := rotate (rotate rule)
  let moved := Proof.cut (Proof.commute
    (a := p) (b := eq.left =ᶠ eq.right) eq.checked) pivot
  let disjoined := Proof.insertNegNeg (rotate moved)
  unassociate (Proof.cut (rotate disjoined) (whole.memberImplies eq.left mem))

structure ClauseTransport (p : ArityFormula ctx) (target replacement : ArityTerm ctx)
    (source whole : ArityClause ctx) where
  changed : ArityClause ctx
  exactTerms : changed.terms = source.terms.map (replaceTerm target.val replacement.val)
  implication : Proof (¬ᶠchanged.formula ∨ᶠ p ∨ᶠ whole.formula)

def clauseTransport (env : TransportFacts ctx) (target replacement : ArityTerm ctx)
    (equality : Proof (p ∨ᶠ (target =ᶠ replacement))) (whole source : ArityClause ctx) (sub : source.terms ⊆ whole.terms) :
    ClauseTransport p target replacement source whole :=
  let mode := Mode.replace target replacement equality
  match source with
  | .single term =>
    let eq := rewriteTerm env mode term.val term.property
    ⟨.single eq.right, rfl, literalImplication env eq whole (sub List.mem_cons_self)⟩
  | .cons term tail =>
    let eq := rewriteTerm env mode term.val term.property
    let head := literalImplication env eq whole (sub List.mem_cons_self)
    let rest := clauseTransport env target replacement equality whole tail
      (fun _ h => sub (List.mem_cons_of_mem _ h))
    ⟨.cons eq.right rest.changed, by simp [ArityClause.terms, rest.exactTerms, mode, TermEquality.right, Mode.right],
      Proof.mergeImplications head rest.implication⟩

end Silmaril.Milawa.Level11.Fertilize.Proofs
