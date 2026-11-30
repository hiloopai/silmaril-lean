module

import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
meta import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

-- Missing variable at context zero, valid at context one.
#guard (decodeFormula 0 2).isNone
#guard (decodeFormula 1 2).isSome

-- A malformed nullary payload and a well-formed hypothesis that cannot refute a closed goal.
#guard (decodeCertificate 0 33).isNone
#guard (decodeCertificate 0 1).isSome
#guard !coding.check 1

-- One binder extends the scope of the reflexivity certificate below it.
#guard (decodeCertificate 0 22).isNone
#guard (coding.decode (.all (.eq 0 0)) 722).isSome

-- The same ZF axiom code must lower successfully and prove the requested sentence.
private def emptySetCode : Nat :=
  encodeCertificate (n := 0) (.ax (.zf 2 (.nul 0 1) #v[none, none]))

#guard (coding.decode ZF.emptySet emptySetCode).isSome
#guard !coding.check emptySetCode

-- Mathlib's empty list code cannot stand for a one-entry partial assignment.
#guard (decodeAssignment 0 1 0).isNone

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
