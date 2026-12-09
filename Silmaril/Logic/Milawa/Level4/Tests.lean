module

import Silmaril.Logic.Milawa.Level4.Thms
import Silmaril.Logic.Milawa.Level4.SplitExtensions.Thms
meta import Silmaril.Logic.Milawa.Level4.Checker.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level4
open Formula (pequal por)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def la : Formula := LimsplitCutoff.literal a
private def lb : Formula := LimsplitCutoff.literal b
private def pa : Formula := pequal a a
private def pb : Formula := pequal b b

private def context (thms : List Formula := []) : Context :=
  { arities := Level3.requiredArities
    axioms := Wrapper.requiredAxioms
    theorems := thms ++ Wrapper.requiredTheorems }

private def checks (tag : String) (claim : Formula) (premises : List Formula)
    (extras : Extras := .none) : Bool :=
  let children := premises.map (fun f => Appeal.node .theorem f [] .none)
  (level.check (context premises) (.node (.ofName tag) claim children extras)).isSome

#guard dispatch.length == 34
#guard (dispatch.map Prod.fst).eraseDups == dispatch.map Prod.fst
#guard dispatch.all (fun (tag, rule) => decide (route (.ofName tag) = rule ∧ rule ≠ .inherited))
#guard Level3.dispatcher.all (fun tag => decide (route (.ofName tag) = .inherited))

#guard checkContext (context [])
#guard (Level3.requiredAxioms ++ Wrapper.addedAxioms).all (Wrapper.requiredAxioms.contains ·)
#guard Wrapper.requiredAxioms.all ((Level3.requiredAxioms ++ Wrapper.addedAxioms).contains ·)
#guard (Level3.requiredTheorems ++ Wrapper.addedTheorems).all (Wrapper.requiredTheorems.contains ·)
#guard Wrapper.requiredTheorems.all ((Level3.requiredTheorems ++ Wrapper.addedTheorems).contains ·)
#guard (List.range Wrapper.requiredAxioms.length).all (fun i =>
  !checkContext { context [] with axioms := Wrapper.requiredAxioms.eraseIdx i })
#guard (List.range Wrapper.requiredTheorems.length).all (fun i =>
  !checkContext { context [] with theorems := Wrapper.requiredTheorems.eraseIdx i })
#guard (List.range Level3.requiredArities.length).all (fun i =>
  !checkContext { context [] with arities := Level3.requiredArities.eraseIdx i })
#guard Level3.requiredArities.all (fun (name, arity) =>
  !checkContext { context [] with arities := (name, arity + 1) :: Level3.requiredArities } &&
  checkContext { context [] with arities := Level3.requiredArities ++ [(name, arity + 1)] })

private def branches : AuxSplit.Branches := ⟨a, b, c⟩

private def checkAuxSplit (shape : AuxSplit.Shape) : Bool :=
  checks shape.method (shape.claim branches) (shape.premises branches)

#guard checkAuxSplit .positive
#guard checkAuxSplit (.positiveWithTail pa)
#guard checkAuxSplit .negative
#guard checkAuxSplit (.disjoinedNegative pa)
#guard checks "CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR" (por la pa) [por pa lb, pequal a b]
#guard checks "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR" (por la pa) [por pa lb, pequal a b]
#guard checks "CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR" (por (por la pa) pa)
  [por pa (por lb pa), pequal a b]
#guard checks "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR" (por (por la pa) pa)
  [por pa (por lb pa), pequal a b]
#guard checks CaseSplit.plainName (CaseSplit.result a a b c)
  [CaseSplit.thenCase a a b, CaseSplit.elseCase a a c]
#guard checks CaseSplit.disjoinedName (por pa (CaseSplit.result a a b c))
  [por pa (CaseSplit.thenCase a a b), por pa (CaseSplit.elseCase a a c)]

private def iffAB : Formula := SplitExtensions.iffTrue a b
private def ifABC : Term := AuxSplit.ifTerm branches
private def notA : Term := AuxSplit.notTerm a
private def lit := AuxSplit.literal

#guard checks SplitExtensions.Rule.doubleNegateOne.tag (por (por la pa) pb)
  [por (por lb pa) pb, iffAB]
#guard checks SplitExtensions.Rule.doubleNegateTwo.tag (por la pa) [por lb pa, iffAB]
#guard !(checks SplitExtensions.Rule.doubleNegateTwo.tag (por la pa)
  [por lb pa, SplitExtensions.iffTrue b a])
#guard !(checks SplitExtensions.Rule.doubleNegateTwo.tag (por la pa) [iffAB, por lb pa])

private def positivePremises : List Formula :=
  [por (por (lit notA) (por lb pa)) pb, por (por la (por (lit c) pa)) pb]

#guard checks SplitExtensions.Rule.positiveOne.tag (por (por (lit ifABC) pa) pb) positivePremises
#guard !(checks SplitExtensions.Rule.positiveOne.tag (por (lit ifABC) (por pa pb)) positivePremises)
#guard step {} (.ofName SplitExtensions.Rule.positiveOne.tag) (por (por (lit ifABC) pa) pb)
  positivePremises .none

#guard checks "CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR" la [lb, iffAB]
#guard checks "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" (por pa la)
  [por pa lb, por pa iffAB]
#guard checks "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR" (por la pa) [por pa lb, iffAB]
#guard checks "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR" (por (por la pa) pb)
  [por pa (por lb pb), iffAB]

private def qnil : Term := .quote .nil
private def qt : Term := .quote .truth
private def invert (t : Term) : Term := AuxSplit.ifTerm ⟨t, qnil, qt⟩

#guard checks "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR" (pequal (invert a) notA) []
#guard checks "CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR"
  (pequal (invert notA) (AuxSplit.notTerm notA)) []

#guard checks "RW.CCSTEP-LEMMA-1" (por (por la pa) pb)
  [por pa (por lb pb), por (por pa pb) iffAB]
#guard checks "RW.CCSTEP-LEMMA-2" (por la pa) [por pa lb, por pa iffAB]
#guard checks "RW.CCSTEP-LEMMA-3" (por la pb) [por lb pb, por pb iffAB]
#guard checks "RW.CCSTEP-LEMMA-4" (por la pb) [lb, por pb iffAB]

#guard checks "CLAUSE.OBVIOUS-TERM-BLDR" (lit (AuxSplit.notTerm qnil)) []
#guard checks "EVAL-LEMMA-1-BLDR" (pequal ifABC c) [pequal a qt, pequal b c]
#guard checks "EVAL-LEMMA-2-BLDR" (pequal ifABC b) [pequal a qnil, pequal c b]

#guard checks "CLAUSE.FACTOR-BLDR-LEMMA-1" (por pa (pequal ifABC c))
  [por pa lb, por pa (pequal a b), por pa (pequal b c)]
#guard checks "CLAUSE.FACTOR-BLDR-LEMMA-2" (por pa (pequal ifABC b))
  [por pa (pequal b qnil), por pa (pequal a b), por pa (pequal c b)]

private def eqAB : Formula := NamedCongruence.equalFormula a b
private def eqNotAB : Formula := NamedCongruence.equalFormula notA (AuxSplit.notTerm b)
#guard checks "BUILD.EQUAL-BY-ARGS" eqNotAB [eqAB]
#guard checks "BUILD.DISJOINED-EQUAL-BY-ARGS" (por pa eqNotAB) [por pa eqAB]

#guard checks "CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE" (pequal a b)
  [lit (NamedCongruence.equalTerm a b)]

#guard checks "BUILD.GENERIC-SUBSET" (por lb la) [la] (.inherited (.subset [la] [lb, la]))

private def cutoffExtras : Extras := .limsplitCutoff ⟨[a], [b], true⟩
private def cutoffChild : Appeal := .node .theorem (por lb la) [] .none
private def cutoff (child : Appeal) : Appeal :=
  .node (.ofName LimsplitCutoff.methodName) (por la lb) [child] cutoffExtras

-- A genuine Level 3 local root has a genuine Level 4 child. Rejecting its
-- grandchild shows that fallback does not skip recursive validation.
private def mixed (child : Appeal) : Appeal :=
  .node (.ofName "BUILD.MODUS-PONENS-LIST") (por la lb) [cutoff child] .none

#guard (level.check (context [por lb la]) (cutoff cutoffChild)).isSome
#guard (level.check (context [por lb la]) (mixed cutoffChild)).isSome
#guard (level.check (context []) (mixed cutoffChild)).isNone
#guard (level.check {} (mixed cutoffChild)).isNone
#guard !(step (context []) (.ofName LimsplitCutoff.methodName) (por la lb) [por lb la] .none)
#guard !(step (context []) (.ofName "BUILD.MODUS-PONENS-LIST") pa [pa] cutoffExtras)

example : Level3.SourceContext (context []) :=
  SourceContext.toLevel3 ((checkContext_iff _).mp (by decide))

example : ∃ witness, Level1.level.Accepts (context [por lb la]) witness (por la lb) :=
  checked_witness (appeal := mixed cutoffChild) (by
    change level.check (context [por lb la]) (mixed cutoffChild) = some (por la lb)
    decide)

#print axioms Level4.checkContext_iff
#print axioms Level4.SourceContext.toLevel3
#print axioms SplitExtensions.sourceOk_iff
#print axioms SplitExtensions.derives
#print axioms step_iff_source
#print axioms accepts_iff_source
#print axioms step_derives
#print axioms level_contract
#print axioms checked_witness
#print axioms check_sound
