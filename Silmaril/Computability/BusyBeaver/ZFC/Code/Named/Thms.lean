module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Named.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCNamedCode

/-! # The explicit named-analysis code agrees with `summarizeNamed`

Agreement holds for every raw named code and every partial assignment, including malformed
codes, out-of-range names and shadowing binders.
-/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.NamedCode

open PartrecCode
open Silmaril.Logic.Halting.ZFC.Certificates

theorem summarize_eval (code : Nat) (images : List (Option Nat)) :
    summarize.eval (Nat.pair code (encList (images.map Encodable.encode))) =
      Part.some (encSummary (Godel.summarizeNamed images code)) :=
  Proofs.Computability.BusyBeaver.ZFC.NamedCode.summarize_eval code images

/-- On an arbitrary input, entries of the stack are read as encoded optional images. -/
theorem summarize_any (x : Nat) : summarize.eval x = Part.some (encSummary
    (Godel.summarizeNamed ((decList x.unpair.2).map fun e => if e = 0 then none else some (e - 1))
      x.unpair.1)) :=
  Proofs.Computability.BusyBeaver.ZFC.NamedCode.summarize_any x

end Silmaril.Computability.BusyBeaver.ZFC.NamedCode
