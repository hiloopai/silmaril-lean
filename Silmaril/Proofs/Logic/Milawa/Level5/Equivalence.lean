module

public import Silmaril.Logic.Milawa.Level5.Context.Defs
public import Silmaril.Logic.Milawa.Level5.Fixed.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.Context
import Silmaril.Proofs.Logic.Milawa.Level5.Propositional

public section

namespace Silmaril.Milawa.Level5.Proofs

open Fixed (Relation negated conditional)
open Formula (pequal pnot por)
open Level1 (Derives)

variable {ctx : Context}

theorem relationTermOk (ad : SourceContext ctx) (r : Relation) {a b : Term}
    (ha : TermOk ctx a) (hb : TermOk ctx b) : TermOk ctx (call r.name [a, b]) := by
  cases r with
  | equal => simp [TermOk, Relation.name, call, Arguments.ofList, Term.wellFormed, Arguments.length,
      Arguments.wellFormed, ad.equalArity, ha, hb, functionName]
  | iff => simp [TermOk, Relation.name, call, Arguments.ofList, Term.wellFormed, Arguments.length,
      Arguments.wellFormed, ad.iffArity, ha, hb, functionName]

theorem relationParts (r : Relation) {a b : Term} (h : TermOk ctx (call r.name [a, b])) :
    TermOk ctx a ∧ TermOk ctx b := by
  have args := (Bool.and_eq_true_iff.mp h).2
  exact ⟨(Bool.and_eq_true_iff.mp args).1,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp args).2).1⟩

theorem equationParts (p : Option Formula) (r : Relation) {a b : Term}
    (h : Derives ctx (withDisjunct p (equation r.name a b))) : TermOk ctx a ∧ TermOk ctx b :=
  relationParts r ((Bool.and_eq_true_iff.mp (stripWellFormed h)).1)

theorem truthOk : TermOk ctx truth := rfl

theorem nilOk : TermOk ctx nil := rfl

theorem negatedOk (ad : SourceContext ctx) {a : Term} (ha : TermOk ctx a) :
    TermOk ctx (negated a) := by
  simp [TermOk, negated, call, Arguments.ofList, Term.wellFormed, Arguments.length,
    Arguments.wellFormed, ad.notArity, ha, functionName]

theorem conditionalTermOk (ad : SourceContext ctx) {a b c : Term}
    (ha : TermOk ctx a) (hb : TermOk ctx b) (hc : TermOk ctx c) :
    TermOk ctx (conditional a b c) := by
  simp [TermOk, conditional, call, Arguments.ofList, Term.wellFormed, Arguments.length,
    Arguments.wellFormed, ad.ifArity, ha, hb, hc, functionName]

theorem pequalOk {a b : Term} (ha : TermOk ctx a) (hb : TermOk ctx b) :
    (pequal a b).wellFormed ctx.hasArity = true :=
  Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem literalOk {a : Term} (ha : TermOk ctx a) :
    (literal a).wellFormed ctx.hasArity = true :=
  pequalOk ha nilOk

theorem orOk {a b : Formula} (ha : a.wellFormed ctx.hasArity = true)
    (hb : b.wellFormed ctx.hasArity = true) : (por a b).wellFormed ctx.hasArity = true :=
  Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem eqToRelation (ad : SourceContext ctx) (p : Option Formula) (r : Relation) {a b : Term}
    (h : Derives ctx (withDisjunct p (pequal a b))) :
    Derives ctx (withDisjunct p (equation r.name a b)) := by
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp (stripWellFormed h)
  let f := por (pnot (pequal a b)) (equation r.name a b)
  have wf : f.wellFormed ctx.hasArity = true :=
    orOk (pequalOk ha hb) (pequalOk (relationTermOk ad r ha hb) truthOk)
  have ok : substitutionOk [("X", a), ("Y", b)] = true := by
    simp [substitutionOk, variableName, termSyntax ha, termSyntax hb]
  have rule : Derives ctx f := by
    cases r with
    | equal => exact instanceOf (sourceAxiom ad (f := Source.axiomEqualWhenSame) (by decide)) [("X", a), ("Y", b)] wf ok
    | iff => exact instanceOf (sourceTheorem ad (f := Source.theoremIffFromPequal) (by decide)) [("X", a), ("Y", b)] wf ok
  exact usePremise p h (addDisjunct h rule)

theorem equalToIff (ad : SourceContext ctx) (p : Option Formula) {a b : Term}
    (h : Derives ctx (withDisjunct p (equation "EQUAL" a b))) :
    Derives ctx (withDisjunct p (equation "IFF" a b)) := by
  have ⟨ha, hb⟩ := equationParts p .equal (a := a) (b := b) h
  have rule : Derives ctx (por (pnot (equation "EQUAL" a b)) (equation "IFF" a b)) :=
    instanceOf (sourceTheorem ad (f := Source.theoremIffFromEqual) (by decide)) [("X", a), ("Y", b)]
      (orOk (pequalOk (relationTermOk ad .equal ha hb) truthOk)
        (pequalOk (relationTermOk ad .iff ha hb) truthOk))
      (by simp [substitutionOk, variableName, termSyntax ha, termSyntax hb])
  exact usePremise p h (addDisjunct h rule)

theorem relationCallSym (ad : SourceContext ctx) (rel : Relation) {a b : Term}
    (wa : TermOk ctx a) (wb : TermOk ctx b) :
    Derives ctx (pequal (call rel.name [a, b]) (call rel.name [b, a])) := by
  let f := pequal (call rel.name [a, b]) (call rel.name [b, a])
  have wf : f.wellFormed ctx.hasArity = true :=
    pequalOk (relationTermOk ad rel wa wb) (relationTermOk ad rel wb wa)
  have ok : substitutionOk [("X", a), ("Y", b)] = true := by
    simp [substitutionOk, variableName, termSyntax wa, termSyntax wb]
  cases rel with
  | equal =>
    exact instanceOf (sourceTheorem ad (f := Source.theoremSymmetryOfEqual) (by decide))
      [("X", a), ("Y", b)] wf ok
  | iff =>
    exact instanceOf (sourceTheorem ad (f := Source.theoremSymmetryOfIff) (by decide))
      [("X", a), ("Y", b)] wf ok

theorem relationSym (ad : SourceContext ctx) (p : Option Formula) (r : Relation) {a b : Term}
    (h : Derives ctx (withDisjunct p (equation r.name a b))) :
    Derives ctx (withDisjunct p (equation r.name b a)) := by
  have ⟨ha, hb⟩ := equationParts p r h
  have wa := relationTermOk ad r ha hb
  have wb := relationTermOk ad r hb ha
  exact eqTrans ad p wb wa truthOk (addDisjunct h (relationCallSym ad r hb ha)) h

theorem relationTrans (ad : SourceContext ctx) (p : Option Formula) (r : Relation) {a b c : Term}
    (ab : Derives ctx (withDisjunct p (equation r.name a b)))
    (bc : Derives ctx (withDisjunct p (equation r.name b c))) :
    Derives ctx (withDisjunct p (equation r.name a c)) := by
  have ⟨ha, hb⟩ := equationParts p r ab
  have hc := (equationParts p r (a := b) bc).2
  let f := por (pnot (equation r.name a b))
    (por (pnot (equation r.name b c)) (equation r.name a c))
  have wf : f.wellFormed ctx.hasArity = true :=
    orOk (stripWellFormed (f := equation r.name a b) ab)
      (orOk (stripWellFormed (f := equation r.name b c) bc) (pequalOk (relationTermOk ad r ha hc) truthOk))
  have ok : substitutionOk [("X", a), ("Y", b), ("Z", c)] = true := by
    simp [substitutionOk, variableName, termSyntax ha, termSyntax hb, termSyntax hc]
  have rule : Derives ctx f := by
    cases r with
    | equal =>
      exact instanceOf (sourceTheorem ad (f := Source.theoremTransitivityOfEqual) (by decide)) [("X", a), ("Y", b), ("Z", c)] wf ok
    | iff =>
      exact instanceOf (sourceTheorem ad (f := Source.theoremTransitivityOfIff) (by decide)) [("X", a), ("Y", b), ("Z", c)] wf ok
  exact usePremise p bc (usePremise p ab (addDisjunct ab rule))

theorem notBoth (ad : SourceContext ctx) {a : Term} (ha : TermOk ctx a) :
    Derives ctx (por (pnot (pequal a truth)) (literal a)) :=
  instanceOf (sourceTheorem ad (f := Source.theoremNotTOrNotNil) (by decide)) [("X", a)]
    (orOk (pequalOk ha truthOk) (literalOk ha))
    (by simp [substitutionOk, variableName, termSyntax ha])

theorem relationFromLiteral (ad : SourceContext ctx) (p : Option Formula) (r : Relation) {a b : Term}
    (ha : TermOk ctx a) (hb : TermOk ctx b)
    (h : Derives ctx (withDisjunct p (literal (call r.name [a, b])))) :
    Derives ctx (withDisjunct p (equation r.name a b)) := by
  have w := relationTermOk ad r ha hb
  let f := por (pequal (call r.name [a, b]) nil) (equation r.name a b)
  have wf : f.wellFormed ctx.hasArity = true := orOk (pequalOk w nilOk) (pequalOk w truthOk)
  have ok : substitutionOk [("X", a), ("Y", b)] = true := by
    simp [substitutionOk, variableName, termSyntax ha, termSyntax hb]
  have rule : Derives ctx f := by
    cases r with
    | equal =>
      exact instanceOf (sourceTheorem ad (f := Source.theoremEqualNilOrT) (by decide)) [("X", a), ("Y", b)] wf ok
    | iff =>
      exact instanceOf (sourceTheorem ad (f := Source.theoremIffNilOrT) (by decide)) [("X", a), ("Y", b)] wf ok
  exact useNegativePremise p h (addDisjunct h rule)

theorem iffFromLiteral (ad : SourceContext ctx) (p : Option Formula) {b : Term}
    (h : Derives ctx (withDisjunct p (literal b))) :
    Derives ctx (withDisjunct p (equation "IFF" b truth)) := by
  have wb := (Bool.and_eq_true_iff.mp (stripWellFormed h)).1
  have rule : Derives ctx (por (pequal b nil) (equation "IFF" b truth)) :=
    instanceOf (sourceTheorem ad (f := Source.theoremIffTWhenNotNil) (by decide)) [("X", b)]
      (orOk (pequalOk wb nilOk) (pequalOk (relationTermOk ad .iff wb truthOk) truthOk))
      (by simp [substitutionOk, variableName, termSyntax wb])
  exact useNegativePremise p h (addDisjunct h rule)

theorem iffToLiteral (ad : SourceContext ctx) (p : Option Formula) {a : Term}
    (h : Derives ctx (withDisjunct p (equation "IFF" a truth))) :
    Derives ctx (withDisjunct p (literal a)) := by
  have wa := (equationParts p .iff (a := a) (b := truth) h).1
  have w := relationTermOk ad .iff wa truthOk
  have rule : Derives ctx (por (literal a) (pequal (call "IFF" [a, truth]) nil)) :=
    instanceOf (sourceTheorem ad (f := Source.theoremIffTWhenNil) (by decide)) [("X", a)]
      (orOk (literalOk wa) (pequalOk w nilOk))
      (by simp [substitutionOk, variableName, termSyntax wa])
  have neg := usePremise p h (addDisjunct h (notBoth ad w))
  exact useNegativePremise p neg (addDisjunct h (commute rule))

theorem replaceIffLiteral (ad : SourceContext ctx) (p : Option Formula) {a b : Term}
    (eq : Derives ctx (withDisjunct p (equation "IFF" a b)))
    (lit : Derives ctx (withDisjunct p (literal b))) :
    Derives ctx (withDisjunct p (literal a)) :=
  iffToLiteral ad p (relationTrans ad p .iff eq (iffFromLiteral ad p lit))

end Silmaril.Milawa.Level5.Proofs
