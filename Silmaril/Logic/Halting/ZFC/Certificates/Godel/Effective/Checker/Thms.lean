module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
public import Mathlib.Computability.Partrec
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.CheckerEffective
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.CheckerAgreement

/-! # Effectiveness of the exact native ZFC refutation check

The numeric checker agrees with decoding followed by the native checker on every raw
certificate code, including malformed syntax, out-of-scope indices, failed freshness and
distinctness conditions, and shadowed names. It is primitive recursive, so the check used
by the natural-number refutation scan is Mathlib computable.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

/-- Each inference step is primitive recursive in the scope, codes and encoded context. -/
theorem checkStep_prim : Primrec checkStep :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkStep_prim

/-- The recursive numeric checker is primitive recursive. -/
theorem checkQuery_prim : Primrec checkQuery :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkQuery_prim

/-- Every premise query has a smaller certificate code. -/
theorem checkStep_lt (query child : CheckQuery) (member : child ∈ (checkStep query).getD []) :
    child.2.1 < query.2.1 :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkStep_lt query child member

/-- The checker accepts when the local step succeeds and every premise is accepted. -/
theorem checkQuery_step (query : CheckQuery) :
    checkQuery query = (checkStep query).any fun premises => premises.all checkQuery :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkQuery_step query

/-- On an encoded native context and goal, the numeric checker accepts exactly when the raw
certificate code decodes at the given scope and the native checker accepts the result. -/
theorem checkQuery_decode {n : Nat} (code : Nat) (Γ : List (Formula n)) (goal : Formula n) :
    checkQuery (n, code, Γ.map encodeFormula, encodeFormula goal) =
      ((decodeCertificate n code).bind fun c => check c Γ goal).isSome :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkQuery_decode code Γ goal

/-- The numeric refutation test is the exact check of the concrete scan. -/
theorem checkRefutationCode_eq (code : Nat) : checkRefutationCode code = coding.check code :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkRefutationCode_eq code

/-- The exact closed-refutation check is primitive recursive. -/
theorem coding_check_primrec : Primrec (fun code : Nat => coding.check code) :=
  (Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkRefutationCode_prim).of_eq
    checkRefutationCode_eq

/-- The exact closed-refutation check is Mathlib computable. -/
theorem coding_check_computable : Computable (fun code : Nat => coding.check code) :=
  coding_check_primrec.to_comp

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
