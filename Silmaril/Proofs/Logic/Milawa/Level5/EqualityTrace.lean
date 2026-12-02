module

public import Silmaril.Logic.Milawa.Level5.EqualityTrace.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.Context
import Silmaril.Proofs.Logic.Milawa.Level5.Equivalence
import Silmaril.Proofs.Logic.Milawa.Level5.Propositional

public section

namespace Silmaril.Milawa.Level5.EqualityTrace.Proofs

open Level5.Proofs
open Fixed (Relation negated conditional)
open Formula (por pequal pnot)
open Level1 (Derives)

variable {ctx : Context}

private theorem instantiatedNegation (ad : SourceContext ctx) {a hyp : Term}
    (ha : TermOk ctx a) (wh : TermOk ctx hyp)
    (template : Formula) (mem : template ∈ Source.theorems)
    (shape : template.substitute [("X", a)] = pequal hyp (negated a)) :
    Derives ctx (pequal hyp (negated a)) := by
  rw [← shape]
  exact instanceOf (sourceTheorem ad mem) [("X", a)]
    (shape ▸ pequalOk wh (negatedOk ad ha))
    (by simp [substitutionOk, variableName, termSyntax ha])

set_option linter.unusedSimpArgs false in
private theorem normalize (ad : SourceContext ctx) {hyp a : Term}
    (h : negativeGuts hyp = some a) (w : TermOk ctx hyp) :
    TermOk ctx a ∧ Derives ctx (pequal hyp (negated a)) := by
  fun_cases negativeGuts hyp <;> simp only [negativeGuts] at h
  · obtain rfl := Option.some.inj h
    have wf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w).2).1
    exact ⟨wf, eqRefl ad w⟩
  · obtain rfl := Option.some.inj h
    have wf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w).2).1
    have pf : Derives ctx (pequal (negated _) (conditional _ nil truth)) :=
      instanceOf (sourceAxiom ad (f := Source.definitionOfNot) (by decide)) [("X", _)]
        (pequalOk (negatedOk ad wf) w) (by simp [substitutionOk, variableName, termSyntax wf])
    exact ⟨wf, eqSym ad none (negatedOk ad wf) w pf⟩
  · obtain rfl := Option.some.inj h
    have wf := (relationParts .equal w).2
    exact ⟨wf, instantiatedNegation ad wf w Source.clauseTheoremStandardizeEqualNilX (by decide) rfl⟩
  · obtain rfl := Option.some.inj h
    have wf := (relationParts .iff w).2
    exact ⟨wf, instantiatedNegation ad wf w Source.clauseTheoremStandardizeIffNilX (by decide) rfl⟩
  · obtain rfl := Option.some.inj h
    have wf := (relationParts .equal w).1
    exact ⟨wf, instantiatedNegation ad wf w Source.clauseTheoremStandardizeEqualXNil (by decide) rfl⟩
  · obtain rfl := Option.some.inj h
    have wf := (relationParts .iff w).1
    exact ⟨wf, instantiatedNegation ad wf w Source.clauseTheoremStandardizeIffXNil (by decide) rfl⟩
  · cases h

private theorem literalsOfNeg (ad : SourceContext ctx) {hyp a : Term}
    (wh : TermOk ctx hyp) (wa : TermOk ctx a)
    (h : Derives ctx (pequal hyp (negated a))) : Derives ctx (por (literal a) (literal hyp)) := by
  have notWf := negatedOk ad wa
  have rule : Derives ctx (por (literal a) (pequal (negated a) truth)) :=
    instanceOf (sourceTheorem ad (f := Source.theoremNotWhenNil) (by decide)) [("X", a)]
      (orOk (literalOk wa) (pequalOk notWf truthOk))
      (by simp [substitutionOk, variableName, termSyntax wa])
  have ht := expand (literalOk wa) (formulaSyntax (literalOk wa)) h
  have eq := eqTrans ad (some (literal a)) wh notWf truthOk ht rule
  exact disjoinedMP eq (notBoth ad wh)

private theorem namedArgsEq {name : String} {t a b : Term}
    (h : namedArgs name t = some (a, b)) : t = call name [a, b] := by
  fun_cases namedArgs name t <;> simp_all [namedArgs, call, Arguments.ofList]
  all_goals grind

private theorem ordered (ad : SourceContext ctx) (r : Relation) {hyp a b : Term}
    (h : Derives ctx (por (literal hyp) (equation r.name a b))) :
    Derives ctx (por (literal hyp)
      (equation r.name (orderedPair a b).1 (orderedPair a b).2)) := by
  unfold orderedPair
  split
  · exact h
  · exact relationSym ad (some (literal hyp)) r h

private theorem namedLeaf (ad : SourceContext ctx) (r : Relation) {hyp a b : Term}
    (wh : TermOk ctx hyp) (h : (negativeGuts hyp >>= namedPair r.name) = some (a, b)) :
    Derives ctx (por (literal hyp) (equation r.name a b)) := by
  cases neg : negativeGuts hyp with
  | none => simp [neg] at h
  | some guts =>
    have ⟨wg, std⟩ := normalize ad neg wh
    cases args : namedArgs r.name guts with
    | none => simp [namedPair, neg, args] at h
    | some xy =>
      obtain ⟨x, y⟩ := xy
      obtain rfl := namedArgsEq args
      have ⟨wx, wy⟩ := relationParts r wg
      have eq := relationFromLiteral ad (some (literal hyp)) r wx wy
        (commute (literalsOfNeg ad wh wg std))
      rw [neg] at h
      change namedPair r.name (call r.name [x, y]) = some (a, b) at h
      unfold namedPair at h
      rw [args] at h
      change (if termLess x y then some (x, y) else if termLess y x then some (y, x) else none) =
        some (a, b) at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact eq
      · split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact relationSym ad (some (literal hyp)) r eq
        · contradiction

private theorem secondaryLeaf (ad : SourceContext ctx) {hyp a b : Term}
    (wh : TermOk ctx hyp) (h : leafPair "SECONDARY" hyp = some (a, b)) :
    Derives ctx (por (literal hyp) (equation "EQUAL" a b)) := by
  simp only [leafPair] at h
  split at h
  · contradiction
  have lit := literalOk wh
  have base : Derives ctx (por (literal hyp) (pequal hyp nil)) := schema lit (formulaSyntax lit)
  have eq := eqToRelation ad (some (literal hyp)) .equal (eqSym ad (some (literal hyp)) wh nilOk base)
  have he := Option.some.inj h
  simpa only [he, Relation.name] using ordered ad .equal eq

private theorem negativeLeaf (ad : SourceContext ctx) {hyp a b : Term}
    (wh : TermOk ctx hyp) (h : leafPair "NEGATIVE-IFF" hyp = some (a, b)) :
    Derives ctx (por (literal hyp) (equation "IFF" a b)) := by
  cases neg : negativeGuts hyp with
  | none => simp [leafPair, neg] at h
  | some guts =>
    have ⟨wg, std⟩ := normalize ad neg wh
    have lits := literalsOfNeg ad wh wg std
    have rule : Derives ctx (por (pequal guts nil) (equation "IFF" guts truth)) :=
      instanceOf (sourceTheorem ad (f := Source.theoremIffTWhenNotNil) (by decide)) [("X", guts)]
        (orOk (pequalOk wg nilOk) (pequalOk (relationTermOk ad .iff wg truthOk) truthOk))
        (by simp [substitutionOk, variableName, termSyntax wg])
    have eq : Derives ctx (por (literal hyp) (equation "IFF" guts truth)) := commute (cut rule lits)
    unfold leafPair at h
    rw [neg] at h
    change (if isConstant guts && guts != nil then none else some (orderedPair truth guts)) =
      some (a, b) at h
    split at h
    · contradiction
    have he := Option.some.inj h
    simpa only [he, Relation.name] using ordered ad .iff (relationSym ad (some (literal hyp)) .iff eq)

private theorem clauseWf (head : Term) (tail : List Term) (h : ∀ t ∈ head :: tail, TermOk ctx t) :
    (clause head tail).wellFormed ctx.hasArity = true := by
  cases tail with
  | nil => exact literalOk (h head (by simp))
  | cons next rest =>
    exact orOk (literalOk (h head (by simp)))
      (clauseWf next rest (fun t ht => h t (List.mem_cons_of_mem _ ht)))

private theorem intoClause (a : Term) (head : Term) (tail : List Term)
    (mem : a ∈ head :: tail) (h : ∀ t ∈ head :: tail, TermOk ctx t) :
    Derives ctx (por (pnot (literal a)) (clause head tail)) := by
  cases tail with
  | nil =>
    have eq : a = head := by simpa using mem
    subst a
    have wf := literalOk (h head (by simp))
    exact schema wf (formulaSyntax wf)
  | cons next rest =>
    have wl := literalOk (h head (by simp))
    have wt := clauseWf next rest (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rcases List.mem_cons.mp mem with rfl | ht
    · exact impliesLeft wl (formulaSyntax wl) wt (formulaSyntax wt)
    · exact implicationTrans
        (intoClause a next rest ht (fun t hmem => h t (List.mem_cons_of_mem _ hmem)))
        (impliesRight wl (formulaSyntax wl) wt (formulaSyntax wt))

private theorem weakenToBox {box : Hypbox} {hyp : Term} {p f : Formula}
    (w : box.wellFormed ctx = true) (mem : hyp ∈ box.left ++ box.right)
    (hp : box.formula = some p) (h : Derives ctx (por (literal hyp) f)) :
    Derives ctx (por p f) := by
  have wf := List.all_eq_true.mp w
  have build : Derives ctx (por (pnot (literal hyp)) p) := by
    obtain ⟨left, right⟩ := box
    cases left with
    | nil =>
      cases right with
      | nil => cases hp
      | cons a as =>
        obtain rfl := Option.some.inj hp
        exact intoClause hyp a as (by simpa using mem) (fun t ht => wf t (by simpa using ht))
    | cons a as =>
      cases right with
      | nil =>
        obtain rfl := Option.some.inj hp
        exact intoClause hyp a as (by simpa using mem) (fun t ht => wf t (by simpa using ht))
      | cons b bs =>
        obtain rfl := Option.some.inj hp
        have leftOk : ∀ t ∈ a :: as, TermOk ctx t :=
          fun t ht => wf t (List.mem_append_left _ ht)
        have rightOk : ∀ t ∈ b :: bs, TermOk ctx t :=
          fun t ht => wf t (List.mem_append_right _ ht)
        have wl := clauseWf a as leftOk
        have wr := clauseWf b bs rightOk
        rcases List.mem_append.mp mem with hl | hr
        · exact implicationTrans (intoClause hyp a as hl leftOk)
            (impliesLeft wl (formulaSyntax wl) wr (formulaSyntax wr))
        · exact implicationTrans (intoClause hyp b bs hr rightOk)
            (impliesRight wl (formulaSyntax wl) wr (formulaSyntax wr))
  exact commute (cut h build)

private theorem leafWitness {box : Hypbox} {p : Formula}
    (w : box.wellFormed ctx = true) (hp : box.formula = some p)
    {m : String} {rel : Relation} {a b : Term}
    (ok : (box.left ++ box.right).any (fun t => leafPair m t == some (a, b)) = true)
    (derive : ∀ hyp, TermOk ctx hyp → leafPair m hyp = some (a, b) →
      Derives ctx (por (literal hyp) (equation rel.name a b))) :
    Derives ctx (por p (equation rel.name a b)) := by
  obtain ⟨hyp, mem, yes⟩ := List.any_eq_true.mp ok
  exact weakenToBox w mem hp (derive hyp (List.all_eq_true.mp w hyp mem) (eq_of_beq yes))

private theorem alignRelation (ad : SourceContext ctx) (p : Formula) (rel : Relation)
    (trace : Trace) (allowed : rel = .iff ∨ trace.relation = .equal)
    (pf : Derives ctx (por p trace.equation)) :
    Derives ctx (por p (equation rel.name trace.lhs trace.rhs)) := by
  cases rel with
  | equal =>
    have h := allowed.resolve_left (by decide)
    simpa [Trace.equation, h, Relation.name] using pf
  | iff =>
    cases h : trace.relation with
    | equal =>
      have eq : Derives ctx (por p (equation "EQUAL" trace.lhs trace.rhs)) := by
        simpa [Trace.equation, h, Relation.name] using pf
      exact equalToIff ad (some p) eq
    | iff => simpa [Trace.equation, h, Relation.name] using pf

private theorem alignChildren (ad : SourceContext ctx) (p : Formula)
    (rel : Relation) (x y : Trace) (h : transitiveRelations rel x y = true)
    (dx : Derives ctx (por p x.equation)) (dy : Derives ctx (por p y.equation)) :
    Derives ctx (por p (equation rel.name x.lhs x.rhs)) ∧
      Derives ctx (por p (equation rel.name y.lhs y.rhs)) := by
  simp only [transitiveRelations, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨alignRelation ad p rel x (h.imp_right And.left) dx,
    alignRelation ad p rel y (h.imp_right And.right) dy⟩

mutual
  private theorem traceDerives (ad : SourceContext ctx) {box : Hypbox} {p : Formula}
      (w : box.wellFormed ctx = true) (hp : box.formula = some p)
      (t : Trace) (ok : t.sourceOk box = true) : Derives ctx (por p t.equation) := by
    cases t with
    | node m rel a b ts proper =>
      simp only [Trace.sourceOk, Bool.and_eq_true] at ok
      have ds := childDerives ad w hp ts ok.2
      have localOk := ok.1.2
      change Derives ctx (por p (equation rel.name a b))
      simp only [Trace.localOk] at localOk
      split at localOk
      · simp only [Bool.and_eq_true, beq_iff_eq] at localOk
        obtain ⟨⟨_, rfl⟩, hit⟩ := localOk
        exact leafWitness w hp hit (fun _ wh e => namedLeaf ad .equal wh e)
      · simp only [Bool.and_eq_true, beq_iff_eq] at localOk
        obtain ⟨⟨_, rfl⟩, hit⟩ := localOk
        exact leafWitness w hp hit (fun _ wh e => secondaryLeaf ad wh e)
      · simp only [Bool.and_eq_true, beq_iff_eq] at localOk
        obtain ⟨⟨_, rfl⟩, hit⟩ := localOk
        exact leafWitness w hp hit (fun _ wh e => namedLeaf ad .iff wh e)
      · simp only [Bool.and_eq_true, beq_iff_eq] at localOk
        obtain ⟨⟨_, rfl⟩, hit⟩ := localOk
        exact leafWitness w hp hit (fun _ wh e => negativeLeaf ad wh e)
      · rename_i x y
        simp only [Bool.and_eq_true, decide_eq_true_eq] at localOk
        obtain ⟨⟨rfl, mid, rfl⟩, rels⟩ := localOk
        have ⟨dx, dy⟩ := alignChildren ad p rel x y rels (ds x (by simp)) (ds y (by simp))
        exact relationTrans ad (some p) rel dx (mid.symm ▸ dy)
      · rename_i x y
        simp only [Bool.and_eq_true, decide_eq_true_eq] at localOk
        obtain ⟨⟨mid, rfl, rfl⟩, rels⟩ := localOk
        have ⟨dx, dy⟩ := alignChildren ad p rel x y rels (ds x (by simp)) (ds y (by simp))
        exact relationTrans ad (some p) rel (relationSym ad (some p) rel dx) (mid.symm ▸ dy)
      · rename_i x y
        simp only [Bool.and_eq_true, decide_eq_true_eq] at localOk
        obtain ⟨⟨rfl, rfl, mid⟩, rels⟩ := localOk
        have ⟨dx, dy⟩ := alignChildren ad p rel x y rels (ds x (by simp)) (ds y (by simp))
        exact relationTrans ad (some p) rel dx (mid.symm ▸ relationSym ad (some p) rel dy)
      · rename_i x
        obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true localOk
        exact alignRelation ad p .iff x (Or.inl rfl) (ds x (by simp))
      · contradiction

  private theorem childDerives (ad : SourceContext ctx) {box : Hypbox} {p : Formula}
      (w : box.wellFormed ctx = true) (hp : box.formula = some p)
      (ts : List Trace) (ok : tracesOk box ts = true) :
      ∀ t ∈ ts, Derives ctx (por p t.equation) := by
    cases ts with
    | nil => simp
    | cons x xs =>
      have ⟨hx, hs⟩ := Bool.and_eq_true_iff.mp ok
      intro y hy
      rcases List.mem_cons.mp hy with eq | hy
      · exact eq.symm ▸ traceDerives ad w hp x hx
      · exact childDerives ad w hp xs hs y hy
end

private theorem nilNotTruth (ad : SourceContext ctx) {a : Term} (h : Derives ctx (pequal a nil)) :
    Derives ctx (pnot (pequal a truth)) :=
  modusPonens h (commute (notBoth ad (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed h)).1))

private theorem unequalQuotes (ad : SourceContext ctx) {a b : Object} (hne : a ≠ b) :
    Derives ctx (pnot (equation "EQUAL" (.quote a) (.quote b))) := by
  let lhs := call "EQUAL" [.quote a, .quote b]
  have w : TermOk ctx lhs := relationTermOk ad .equal (a := .quote a) (b := .quote b) rfl rfl
  have claim : Derives ctx (pequal lhs nil) :=
    .step (method := .baseEval) (premises := []) (extras := .none)
      (by
        have ws := formulaSyntax (pequalOk w nilOk)
        simp only [Level1.step, ws, Bool.true_and]
        change lhs.wellFormed ctx.hasArity (fun _ => true) &&
          decide (Level1.baseEval "EQUAL" [a, b] = some Object.nil) = true
        simp [w, Level1.baseEval, Object.bool, hne])
      (by simp)
  exact nilNotTruth ad claim

private theorem relationCallCongr (ad : SourceContext ctx) (rel : Relation) {a b c : Term}
    (wa : TermOk ctx a) (wbc : Derives ctx (pequal b c)) :
    Derives ctx (pequal (call rel.name [a, b]) (call rel.name [a, c])) := by
  have ⟨wb, wc⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed wbc)
  let result := pequal (call rel.name [a, b]) (call rel.name [a, c])
  let guarded := por (pnot (pequal a a)) (por (pnot (pequal b c)) result)
  have wf : guarded.wellFormed ctx.hasArity = true :=
    orOk (pequalOk wa wa) (orOk (pequalOk wb wc)
      (pequalOk (relationTermOk ad rel wa wb) (relationTermOk ad rel wa wc)))
  have ok : Level1.functionalEqualityOk [] [] guarded = true := by
    simp [guarded, result, Level1.functionalEqualityOk, call, Arguments.ofList, Arguments.toList]
  have pf : Derives ctx guarded :=
    .step (method := .functionalEquality) (premises := []) (extras := .none)
      (by simp [Level1.step, wf, formulaSyntax wf, ok]) (by simp)
  exact modusPonens wbc (modusPonens (eqRefl ad wa) pf)

private theorem oppositeNil (ad : SourceContext ctx) (r : Relation) {a : Term} (wa : TermOk ctx a) :
    Derives ctx (pequal (call r.name [negated a, a]) nil) := by
  have wn := negatedOk ad wa
  have wf := pequalOk (relationTermOk ad r wn wa) nilOk
  have ok : substitutionOk [("X", a)] = true := by
    simp [substitutionOk, variableName, termSyntax wa]
  cases r with
  | iff =>
    exact instanceOf (sourceTheorem ad (f := Source.theoremNotXAndXUnderIff) (by decide))
      [("X", a)] wf ok
  | equal =>
    have neg : Derives ctx (pnot (pequal (negated a) a)) :=
      instanceOf (sourceTheorem ad (f := Source.theoremInequalityOfNotXAndX) (by decide))
        [("X", a)] (pequalOk wn wa) ok
    have eq : Derives ctx (por (pequal (negated a) a) (pequal (call "EQUAL" [negated a, a]) nil)) :=
      instanceOf (sourceAxiom ad (f := Source.axiomEqualWhenDiff) (by decide))
        [("X", negated a), ("Y", a)] (orOk (pequalOk wn wa) wf)
        (by simp [substitutionOk, variableName, termSyntax wa, termSyntax wn])
    exact modusPonensNot neg eq

private theorem opposite (ad : SourceContext ctx) (r : Relation) {a b : Term} (wb : TermOk ctx b)
    (isOpposite : negativeGuts b = some a) : Derives ctx (pnot (equation r.name a b)) := by
  have ⟨wa, normalized⟩ := normalize ad isOpposite wb
  have wn := negatedOk ad wa
  have w₁ := relationTermOk ad r wa wb
  have w₂ := relationTermOk ad r wa wn
  have w₃ := relationTermOk ad r wn wa
  have ab := relationCallCongr ad r wa normalized
  have swapped := relationCallSym ad r wa wn
  exact nilNotTruth ad
    (eqTrans ad none w₁ w₂ nilOk ab (eqTrans ad none w₂ w₃ nilOk swapped (oppositeNil ad r wa)))

private theorem contradictionDerives (ad : SourceContext ctx) {t : Trace} {p : Formula}
    (yes : t.contradiction = true) (h : Derives ctx (por p t.equation)) : Derives ctx p := by
  have wb := (equationParts (some p) t.relation (a := t.lhs) (b := t.rhs) h).2
  have neg : Derives ctx (pnot t.equation) := by
    simp only [Trace.contradiction, Bool.or_eq_true, beq_iff_eq] at yes
    rcases yes with shape | why
    · unfold Trace.equation
      cases rel : t.relation with
      | equal =>
        rw [rel] at shape
        simp only [Bool.and_eq_true, bne_iff_ne] at shape
        obtain ⟨⟨left, right⟩, ne⟩ := shape
        cases l : t.lhs <;> simp [l, isConstant] at left
        cases r : t.rhs <;> simp [r, isConstant] at right
        rw [r] at ne
        exact unequalQuotes ad (fun e => ne (l.trans (congrArg Term.quote e)))
      | iff =>
        rw [rel] at shape
        simp only [Bool.and_eq_true, beq_iff_eq] at shape
        rw [shape.1, shape.2]
        exact sourceTheorem ad (f := Source.rwEqtraceContradictionLemma1) (by decide)
    · exact opposite ad t.relation wb why
  exact modusPonensNot neg (commute h)

theorem derives (ad : SourceContext ctx) {contradiction : Bool} {claim : Formula}
    {premises : List Formula} {trace : Trace} {box : Hypbox}
    (ok : sourceOk ctx contradiction claim premises trace box = true) : Derives ctx claim := by
  simp only [sourceOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_, boxOk⟩, trOk⟩, mode⟩, result⟩ := ok
  cases hb : box.formula with
  | none => simp [hb] at result
  | some p =>
    have pf := traceDerives ad boxOk hb trace trOk
    cases contradiction with
    | false =>
      have he : claim = por p trace.equation := by simpa [hb] using result
      exact he.symm ▸ pf
    | true =>
      have he : claim = p := by simpa [hb] using result
      have yes : trace.contradiction = true := (Bool.and_eq_true_iff.mp mode).1
      exact he.symm ▸ contradictionDerives ad yes pf

end Silmaril.Milawa.Level5.EqualityTrace.Proofs
