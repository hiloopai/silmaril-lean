module

import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Thms
meta import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Thms

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

private def accepts {n : Nat} (c : Certificate n) (Γ : List (Formula n)) (goal : Formula n) : Bool :=
  checkQuery (n, encodeCertificate c, Γ.map encodeFormula, encodeFormula goal)

private def nativeAccepts {n : Nat} (c : Certificate n) (Γ : List (Formula n))
    (goal : Formula n) : Bool :=
  (check c Γ goal).isSome

-- Propositional, quantifier and equality rules.
#guard accepts (n := 0) (.impI .hyp) [] (.imp .bot .bot)
#guard accepts (n := 0) (.allI (.eqRefl 0)) [] (.all (.eq 0 0))
#guard accepts (n := 1) (.exI 0 (.eqRefl 0)) [] (.ex (.eq 0 0))
#guard accepts (n := 1) (.allE (.eq 0 0) 0 (.allI (.eqRefl 0))) [] (.eq 0 0)
#guard accepts (n := 2) (.eqSub (.eq 0 0) 0 1 .hyp (.eqRefl 0)) [.eq 0 1] (.eq 1 1)

-- Rejections agree with the native checker.
#guard !accepts (n := 0) (.impI .hyp) [] (.imp .bot (.neg .bot))
#guard nativeAccepts (n := 0) (.impI .hyp) [] (.imp .bot (.neg .bot)) ==
  accepts (n := 0) (.impI .hyp) [] (.imp .bot (.neg .bot))
#guard !accepts (n := 2) (.eqSub (.eq 0 0) 0 1 .hyp (.eqRefl 0)) [.eq 1 0] (.eq 1 1)

-- Malformed raw codes: a hypothesis leaf with a payload, an out-of-scope reflexivity
-- index, and a tag past the last rule.
#guard !checkQuery (1, 32 * 5 + 1, [encodeFormula (n := 1) .bot], 1)
#guard !checkQuery (1, 32 * 1 + 22, [], 32 * Nat.pair 1 1 + 2)
#guard !checkQuery (0, 24, [], 1)

-- The numeric test is the exact check of the scan on an initial segment of codes.
#guard (List.range 512).all fun code => checkRefutationCode code == coding.check code

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
