module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Defs
public import Mathlib.Computability.Primrec.List
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.NamedAnalysis
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.NamedCanonical

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

/-- The numeric output agrees with native named decoding, syntactic occurrences,
and partial scoping on all raw inputs. -/
theorem summarizeNamed_eq {k n : Nat} (σ : Fin k → Option (Fin n)) (code : Nat) :
    summarizeNamed (assignmentImages σ) code = (decodeNamed k code).map
      (fun p => (p.vars.map Fin.val, (p.scope σ).map encodeFormula)) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.summarizeNamed_eq σ code

/-- Named analysis is primitive recursive in the partial assignment and the raw code. -/
theorem summarizeNamed_prim : Primrec₂ summarizeNamed :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.summarizeNamed_prim

/-- A successful named decode re-encodes to its exact source code. -/
theorem encodeNamed_of_decode {k code : Nat} {p : Named.Formula (Fin k)}
    (h : decodeNamed k code = some p) : encodeNamed p = code :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.encodeNamed_of_decode h

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
