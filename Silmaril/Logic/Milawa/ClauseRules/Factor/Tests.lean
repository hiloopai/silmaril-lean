module

import Silmaril.Logic.Milawa.ClauseRules.Thms
import Silmaril.Logic.Milawa.Builders.Thms
import Silmaril.Logic.Milawa.Level1.Thms

open Silmaril.Milawa
open Silmaril.Milawa.Builders
open Silmaril.Milawa.ClauseRules

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def e : Term := .var "E"
private def f (x : Term) : Term := .call "F" (.cons x .nil)

private def ctx : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1), ("G", 2)]
  axioms := [Source.reflexivity, Source.ifNil, Source.ifNotNil]
  theorems := [Source.symmetry, Source.transitivity]

private theorem normal : NormalArities ctx := by constructor <;> decide

private theorem basis : FactorBasis ctx :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

private def factorTag := "CLAUSE.FACTOR-BLDR"

private def duplicateAssignment : Assignment := [(a, true), (a, false), (b, false)]
private def nested : Term := ifTerm (ifTerm a b c) d e
private def duplicateClaim : Formula := .por
  (.por (.pequal a nilTerm) (.por (literal a) (literal b))) (.pequal nested e)
private def duplicateExtras : Option FactorExtras := some ⟨nested, duplicateAssignment⟩

-- Lookup uses the factored test and the first binding for repeated keys.
example : factor duplicateAssignment nested = e := by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [] duplicateExtras = true := by decide +kernel
example : ∃ appeal, Level1.level.Accepts ctx appeal duplicateClaim :=
  factorCheck_witness basis normal (by decide +kernel : factorCheck ctx factorTag duplicateClaim []
    duplicateExtras = true)

example : factor [(a, false)] (ifTerm a b c) = c := by decide +kernel
example : factor [(a, true)] (ifTerm d (ifTerm a b c) e) =
    ifTerm d b e := by decide +kernel
example : factor [(a, true)] (f (ifTerm a b c)) = f b := by decide +kernel
example : factor [(a, true)] (Term.quote (.nat 5)) = .quote (.nat 5) := by decide +kernel

-- Dual substitution traverses nested lambda actuals and preserves both bodies.
private def lambdaBody : Term := .lambda ["Y"] (f (.var "Y")) (.cons (.var "X") .nil)
private def lam : Term := .lambda ["X"] lambdaBody (.cons (ifTerm a b c) .nil)
private def factoredLam : Term := .lambda ["X"] lambdaBody (.cons b .nil)
private def lambdaClaim : Formula := .por (.pequal a nilTerm) (.pequal lam factoredLam)

example : factor [(a, true)] lam = factoredLam := by decide +kernel
example : factorCheck ctx factorTag lambdaClaim [] (some ⟨lam, [(a, true)]⟩) = true :=
  by decide +kernel
example : ∃ appeal, Level1.level.Accepts ctx appeal lambdaClaim :=
  factorCheck_witness basis normal (by decide +kernel :
    factorCheck ctx factorTag lambdaClaim [] (some ⟨lam, [(a, true)]⟩) = true)

-- Guards depend on the typed source shape and arities. Context entries are
-- checked by the separate proof interface.
example : factorCheck {ctx with axioms := [], theorems := []}
    factorTag duplicateClaim [] duplicateExtras = true := by decide +kernel
example : factorCheck ctx "OTHER" duplicateClaim [] duplicateExtras = false := by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [duplicateClaim] duplicateExtras = false :=
  by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [] none = false := by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [] (some ⟨nested, []⟩) = false :=
  by decide +kernel
example : factorCheck ctx factorTag (.pequal nested e) [] duplicateExtras = false := by decide +kernel
example : factorCheck {ctx with arities := [("IF", 2)]}
    factorTag duplicateClaim [] duplicateExtras = false := by decide +kernel
example : factorCheck ctx factorTag (.por (.pequal (.call "MISSING" .nil) nilTerm) (.pequal a a))
    [] (some ⟨a, [(.call "MISSING" .nil, true)]⟩) = false := by decide +kernel

#print axioms factorFormula_iff
#print axioms factorCheck_iff
#print axioms factorCheck_derives
#print axioms factorCheck_witness
#print axioms Disjunction.deriveOfSameLeaves
#print axioms Disjunction.deriveOfSubset
