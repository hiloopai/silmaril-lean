module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs

/-! Local guards shared by the equality-based default split and clause update rules. -/

@[expose] public section

namespace Silmaril.Milawa.Level4.ReplaceLiteral

open Formula (pequal pnot por)

def lastMethod (method : String) : Bool :=
  method == "CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR" || method == "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR"

def middleMethod (method : String) : Bool :=
  method == "CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR" || method == "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR"

def literal (term : Term) : Formula := pnot (pequal term (.quote .nil))

def SourceGuard (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Prop :=
  extrasNil = true ∧ ∃ a b p,
    (lastMethod method = true ∧ claim = por (literal a) p ∧
      premises = [por p (literal b), pequal a b]) ∨
    (∃ q, middleMethod method = true ∧ claim = por (por (literal a) p) q ∧
      premises = [por p (por (literal b) q), pequal a b])

def sourceOk (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) : Bool :=
  extrasNil && match claim, premises with
  | .por (.pnot (.pequal a (.quote (.symbol "NIL")))) p, [premise, .pequal lhs b] =>
    lastMethod method && decide (a = lhs ∧ premise = por p (literal b))
  | .por (.por (.pnot (.pequal a (.quote (.symbol "NIL")))) p) q, [premise, .pequal lhs b] =>
    middleMethod method && decide (a = lhs ∧ premise = por p (por (literal b) q))
  | _, _ => false

end Silmaril.Milawa.Level4.ReplaceLiteral
