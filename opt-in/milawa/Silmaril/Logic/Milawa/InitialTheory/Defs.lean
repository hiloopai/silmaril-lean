module

public import Silmaril.Logic.Milawa.Admission.Syntax

@[expose] public section

namespace Silmaril.Milawa.InitialTheory

local notation "var" => Term.var
local notation "num" => fun n => Term.quote (Object.nat n)
local notation "truth" => Term.quote (Object.symbol "T")
local notation "falsity" => Term.quote Object.nil
local notation "app" => fun name args => Term.call name (Arguments.ofList args)
local infix:60 " ≐ " => Formula.pequal
local infixr:35 " ∨ₘ " => Formula.por
local prefix:70 "¬ₘ " => Formula.pnot

/-- The literal part of the pinned `core.initial-axioms`, in source order. -/
def literalClauses : List (String × Formula) :=
  [("reflexivity",
     var "X" ≐ var "X"),
   ("equality",
     ¬ₘ (var "X1" ≐ var "Y1") ∨ₘ
     ¬ₘ (var "X2" ≐ var "Y2") ∨ₘ ¬ₘ (var "X1" ≐ var "X2") ∨ₘ var "Y1" ≐ var "Y2"),
   ("t-not-nil",
     ¬ₘ (truth ≐ falsity)),
   ("equal-when-same",
     ¬ₘ (var "X" ≐ var "Y") ∨ₘ app "EQUAL" [var "X", var "Y"] ≐ truth),
   ("equal-when-diff",
     var "X" ≐ var "Y" ∨ₘ app "EQUAL" [var "X", var "Y"] ≐ falsity),
   ("if-when-nil",
     ¬ₘ (var "X" ≐ falsity) ∨ₘ app "IF" [var "X", var "Y", var "Z"] ≐ var "Z"),
   ("if-when-not-nil",
     var "X" ≐ falsity ∨ₘ app "IF" [var "X", var "Y", var "Z"] ≐ var "Y"),
   ("consp-of-cons",
     app "CONSP" [app "CONS" [var "X", var "Y"]] ≐ truth),
   ("car-of-cons",
     app "CAR" [app "CONS" [var "X", var "Y"]] ≐ var "X"),
   ("cdr-of-cons",
     app "CDR" [app "CONS" [var "X", var "Y"]] ≐ var "Y"),
   ("consp-nil-or-t",
     app "CONSP" [var "X"] ≐ falsity ∨ₘ app "CONSP" [var "X"] ≐ truth),
   ("car-when-not-consp",
     ¬ₘ (app "CONSP" [var "X"] ≐ falsity) ∨ₘ app "CAR" [var "X"] ≐ falsity),
   ("cdr-when-not-consp",
     ¬ₘ (app "CONSP" [var "X"] ≐ falsity) ∨ₘ app "CDR" [var "X"] ≐ falsity),
   ("cons-of-car-and-cdr",
     app "CONSP" [var "X"] ≐ falsity ∨ₘ
     app "CONS" [app "CAR" [var "X"], app "CDR" [var "X"]] ≐ var "X"),
   ("symbolp-nil-or-t",
     app "SYMBOLP" [var "X"] ≐ falsity ∨ₘ app "SYMBOLP" [var "X"] ≐ truth),
   ("symbol-<-nil-or-t",
     app "SYMBOL-<" [var "X", var "Y"] ≐ falsity ∨ₘ app "SYMBOL-<" [var "X", var "Y"] ≐ truth),
   ("irreflexivity-of-symbol-<",
     app "SYMBOL-<" [var "X", var "X"] ≐ falsity),
   ("antisymmetry-of-symbol-<",
     app "SYMBOL-<" [var "X", var "Y"] ≐ falsity ∨ₘ app "SYMBOL-<" [var "Y", var "X"] ≐ falsity),
   ("transitivity-of-symbol-<",
     app "SYMBOL-<" [var "X", var "Y"] ≐ falsity ∨ₘ
     app "SYMBOL-<" [var "Y", var "Z"] ≐ falsity ∨ₘ app "SYMBOL-<" [var "X", var "Z"] ≐ truth),
   ("trichotomy-of-symbol-<",
     app "SYMBOLP" [var "X"] ≐ falsity ∨ₘ
     app "SYMBOLP" [var "Y"] ≐ falsity ∨ₘ
     app "SYMBOL-<" [var "X", var "Y"] ≐ truth ∨ₘ
     app "SYMBOL-<" [var "Y", var "X"] ≐ truth ∨ₘ var "X" ≐ var "Y"),
   ("symbol-<-completion-left",
     app "SYMBOLP" [var "X"] ≐ truth ∨ₘ
     app "SYMBOL-<" [var "X", var "Y"] ≐ app "SYMBOL-<" [falsity, var "Y"]),
   ("symbol-<-completion-right",
     app "SYMBOLP" [var "Y"] ≐ truth ∨ₘ
     app "SYMBOL-<" [var "X", var "Y"] ≐ app "SYMBOL-<" [var "X", falsity]),
   ("disjoint-symbols-and-naturals",
     app "SYMBOLP" [var "X"] ≐ falsity ∨ₘ app "NATP" [var "X"] ≐ falsity),
   ("disjoint-symbols-and-conses",
     app "SYMBOLP" [var "X"] ≐ falsity ∨ₘ app "CONSP" [var "X"] ≐ falsity),
   ("disjoint-naturals-and-conses",
     app "NATP" [var "X"] ≐ falsity ∨ₘ app "CONSP" [var "X"] ≐ falsity),
   ("natp-nil-or-t",
     app "NATP" [var "X"] ≐ falsity ∨ₘ app "NATP" [var "X"] ≐ truth),
   ("natp-of-plus",
     app "NATP" [app "+" [var "A", var "B"]] ≐ truth),
   ("commutativity-of-+",
     app "+" [var "A", var "B"] ≐ app "+" [var "B", var "A"]),
   ("associativity-of-+",
     app "+" [app "+" [var "A", var "B"], var "C"] ≐
       app "+" [var "A", app "+" [var "B", var "C"]]),
   ("plus-when-not-natp-left",
     app "NATP" [var "A"] ≐ truth ∨ₘ app "+" [var "A", var "B"] ≐ app "+" [num 0, var "B"]),
   ("plus-of-zero-when-natural",
     app "NATP" [var "A"] ≐ falsity ∨ₘ app "+" [var "A", num 0] ≐ var "A"),
   ("<-nil-or-t",
     app "<" [var "X", var "Y"] ≐ falsity ∨ₘ app "<" [var "X", var "Y"] ≐ truth),
   ("irreflexivity-of-<",
     app "<" [var "A", var "A"] ≐ falsity),
   ("less-of-zero-right",
     app "<" [var "A", num 0] ≐ falsity),
   ("less-of-zero-left-when-natp",
     app "NATP" [var "A"] ≐ falsity ∨ₘ
     app "<" [num 0, var "A"] ≐ app "IF" [app "EQUAL" [var "A", num 0], falsity, truth]),
   ("less-completion-left",
     app "NATP" [var "A"] ≐ truth ∨ₘ app "<" [var "A", var "B"] ≐ app "<" [num 0, var "B"]),
   ("less-completion-right",
     app "NATP" [var "B"] ≐ truth ∨ₘ app "<" [var "A", var "B"] ≐ falsity),
   ("transitivity-of-<",
     app "<" [var "A", var "B"] ≐ falsity ∨ₘ
     app "<" [var "B", var "C"] ≐ falsity ∨ₘ app "<" [var "A", var "C"] ≐ truth),
   ("trichotomy-of-<-when-natp",
     app "NATP" [var "A"] ≐ falsity ∨ₘ
     app "NATP" [var "B"] ≐ falsity ∨ₘ
     app "<" [var "A", var "B"] ≐ truth ∨ₘ
     app "<" [var "B", var "A"] ≐ truth ∨ₘ var "A" ≐ var "B"),
   ("one-plus-trick",
     app "<" [var "A", var "B"] ≐ falsity ∨ₘ
     app "<" [var "B", app "+" [num 1, var "A"]] ≐ falsity),
   ("natural-less-than-one-is-zero",
     app "NATP" [var "A"] ≐ falsity ∨ₘ app "<" [var "A", num 1] ≐ falsity ∨ₘ var "A" ≐ num 0),
   ("less-than-of-plus-and-plus",
     app "<" [app "+" [var "A", var "B"], app "+" [var "A", var "C"]] ≐
       app "<" [var "B", var "C"]),
   ("natp-of-minus",
     app "NATP" [app "-" [var "A", var "B"]] ≐ truth),
   ("minus-when-subtrahend-as-large",
     app "<" [var "B", var "A"] ≐ truth ∨ₘ app "-" [var "A", var "B"] ≐ num 0),
   ("minus-cancels-summand-right",
     app "-" [app "+" [var "A", var "B"], var "B"] ≐
       app "IF" [app "NATP" [var "A"], var "A", num 0]),
   ("less-of-minus-left",
     app "<" [var "B", var "A"] ≐ falsity ∨ₘ
     app "<" [app "-" [var "A", var "B"], var "C"] ≐
       app "<" [var "A", app "+" [var "B", var "C"]]),
   ("less-of-minus-right",
     app "<" [var "A", app "-" [var "B", var "C"]] ≐
       app "<" [app "+" [var "A", var "C"], var "B"]),
   ("plus-of-minus-right",
     app "<" [var "C", var "B"] ≐ falsity ∨ₘ
     app "+" [var "A", app "-" [var "B", var "C"]] ≐
       app "-" [app "+" [var "A", var "B"], var "C"]),
   ("minus-of-minus-right",
     app "<" [var "C", var "B"] ≐ falsity ∨ₘ
     app "-" [var "A", app "-" [var "B", var "C"]] ≐
       app "-" [app "+" [var "A", var "C"], var "B"]),
   ("minus-of-minus-left",
     app "-" [app "-" [var "A", var "B"], var "C"] ≐
       app "-" [var "A", app "+" [var "B", var "C"]]),
   ("equal-of-minus-property",
     app "<" [var "B", var "A"] ≐ falsity ∨ₘ
     app "EQUAL" [app "-" [var "A", var "B"], var "C"] ≐
       app "EQUAL" [var "A", app "+" [var "B", var "C"]]),
   ("closed-universe",
     app "NATP" [var "X"] ≐ truth ∨ₘ
     app "SYMBOLP" [var "X"] ≐ truth ∨ₘ app "CONSP" [var "X"] ≐ truth)]

/-- The final four initial formulas after source surface translation. -/
def equationClauses : List (String × Formula) :=
  [("definition-of-not",
     app "NOT" [var "X"] ≐ app "IF" [var "X", falsity, truth]),
   ("definition-of-rank",
     app "RANK" [var "X"] ≐
       app "IF" [
         app "CONSP" [var "X"],
         app "+" [
           num 1,
           app "+" [app "RANK" [app "CAR" [var "X"]], app "RANK" [app "CDR" [var "X"]]]],
         num 0]),
   ("definition-of-ord<",
     app "ORD<" [var "X", var "Y"] ≐
       app "IF" [
         app "NOT" [app "CONSP" [var "X"]],
         app "IF" [app "CONSP" [var "Y"], truth, app "<" [var "X", var "Y"]],
         app "IF" [
           app "NOT" [app "CONSP" [var "Y"]],
           falsity,
           app "IF" [
             app "NOT" [
               app "EQUAL" [app "CAR" [app "CAR" [var "X"]], app "CAR" [app "CAR" [var "Y"]]]],
             app "ORD<" [app "CAR" [app "CAR" [var "X"]], app "CAR" [app "CAR" [var "Y"]]],
             app "IF" [
               app "NOT" [
                 app "EQUAL" [app "CDR" [app "CAR" [var "X"]], app "CDR" [app "CAR" [var "Y"]]]],
               app "<" [app "CDR" [app "CAR" [var "X"]], app "CDR" [app "CAR" [var "Y"]]],
               app "IF" [truth, app "ORD<" [app "CDR" [var "X"], app "CDR" [var "Y"]], falsity]]]]]),
   ("definition-of-ordp",
     app "ORDP" [var "X"] ≐
       app "IF" [
         app "NOT" [app "CONSP" [var "X"]],
         app "NATP" [var "X"],
         app "IF" [
           app "CONSP" [app "CAR" [var "X"]],
           app "IF" [
             app "ORDP" [app "CAR" [app "CAR" [var "X"]]],
             app "IF" [
               app "NOT" [app "EQUAL" [app "CAR" [app "CAR" [var "X"]], num 0]],
               app "IF" [
                 app "<" [num 0, app "CDR" [app "CAR" [var "X"]]],
                 app "IF" [
                   app "ORDP" [app "CDR" [var "X"]],
                   app "IF" [
                     app "CONSP" [app "CDR" [var "X"]],
                     app "ORD<" [
                       app "CAR" [app "CAR" [app "CDR" [var "X"]]],
                       app "CAR" [app "CAR" [var "X"]]],
                     truth],
                   falsity],
                 falsity],
               falsity],
             falsity],
           falsity]])]

/-- The source seed has an empty theorem table. NOT's equation is present before its
arity is registered by the first DEFINE. -/
def context : Context where
  arities := prefixContext.arities
  axioms := (literalClauses ++ equationClauses).map Prod.snd
  baseEval := true
  induction := true

/-- Interpret the object operations and preinstalled functions at their source arities.
Other assignments are arbitrary. The arithmetic is the standalone unbounded arithmetic. -/
def interpretation (fallback : Interpretation) : Interpretation :=
  ordinalInterpretation (baseInterpretation fun name args =>
    match name, args with
    | "NOT", [x] => Object.ofBool (decide (x = .nil))
    | "RANK", [x] => .nat x.rank
    | name, args => fallback name args)

end Silmaril.Milawa.InitialTheory
