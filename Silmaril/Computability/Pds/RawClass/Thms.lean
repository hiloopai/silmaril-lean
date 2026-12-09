module

public import Silmaril.Computability.Pds.RawClass.Defs
public import Silmaril.Computability.Pds.Represent.Thms
public import Silmaril.Computability.Pds.Checker.Thms
import Silmaril.Proofs.Computability.Pds.RawClass

/-!
# The raw PDS language through the representation bridge

`rawReach_iff_checker` and `rawReach_encQuery` say what the raw language is: the bit form of the
list-model checker's accepted strings, and, on a canonical encoding, validity plus reachability.
`natLanguage_rawReach_encQuery` carries that through the sentinel representation.

`exptime_rawReach_of` is the class statement, and it is **conditional**: its hypothesis
`Task.rawSolver` is the future raw solver's execution and running-time theorem, which is not
proved anywhere. No unconditional membership, and no hardness, is claimed for `rawReach`.

`exptime_unaryHead` and `p_unaryHead` are unconditional, for the much smaller language of the
existing Boolean-input unary reader. They show the interface `HasRawTimeDecider` is met by an
actual machine, and the bridge carries it to `Complexity.P` and `Complexity.EXPTIME`.
-/

public section

namespace Silmaril.Computability.Pds.RawClass

open Silmaril.Computability
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Represent
open Silmaril.Computability.UniformHaltingClock

/-! ## The raw language -/

/-- **The raw language is the list-model checker's language on the bit transport.** -/
theorem rawReach_iff_checker (bs : List Bool) :
    rawReach bs ↔ ∃ ts, Machine.bitsToken bs = some ts ∧ Checker.decideEncodedReach ts = true :=
  Proofs.Computability.Pds.RawClass.rawReach_iff_checker bs

/-- On a canonical encoding: validity and reachability. -/
theorem rawReach_encQuery (q : Encode.Query) :
    rawReach (Machine.tokensBits (Encode.encQuery q)) ↔
      Checker.valid q = true ∧
        q.system.Reaches (Saturation.configSet q.automaton) (Checker.queryConfig q) :=
  Proofs.Computability.Pds.RawClass.rawReach_encQuery q

/-- The number representing a canonical encoding is in the represented language exactly when
the query is valid and its configuration reaches the target set. -/
theorem natLanguage_rawReach_encQuery (q : Encode.Query) :
    natLanguage rawReach (encodeBits (Machine.tokensBits (Encode.encQuery q))) ↔
      Checker.valid q = true ∧
        q.system.Reaches (Saturation.configSet q.automaton) (Checker.queryConfig q) :=
  (natLanguage_encodeBits _ _).trans (rawReach_encQuery q)

/-! ## The conditional class statement -/

/-- **Conditional on the unproved raw solver** (`Task.rawSolver`): the represented raw
reachability language is in the repository's `EXPTIME`. -/
theorem exptime_rawReach_of (solver : Task.rawSolver) :
    Complexity.EXPTIME .binary (natLanguage rawReach) :=
  exptime_natLanguage solver

/-! ## An unconditional instance -/

/-- An exact `Stage.runSteps` run is a `Program.Path` of the same length. -/
theorem path_of_runSteps {p : Program} {k : Nat} {c c' : p.tm.Cfg}
    (h : Stage.runSteps p.tm.m k c = some c') : p.Path k c c' :=
  Proofs.Computability.Pds.RawClass.path_of_runSteps h

/-- The unary reader decides `unaryHead` on every raw list in at most `|bs| + 2` transitions. -/
theorem bitProgram_decides (bs : List Bool) :
    ∃ result steps, RawReturns bitProgram bs result steps ∧ steps ≤ bs.length + 2 ∧
      (result = true ↔ unaryHead bs) :=
  Proofs.Computability.Pds.RawClass.bitProgram_decides bs

theorem unaryHead_polynomial : HasRawTimeDecider .polynomial unaryHead :=
  Proofs.Computability.Pds.RawClass.unaryHead_polynomial

theorem unaryHead_exponential : HasRawTimeDecider .exponential unaryHead :=
  Proofs.Computability.Pds.RawClass.unaryHead_exponential

theorem p_unaryHead : Complexity.P .binary (natLanguage unaryHead) :=
  p_natLanguage unaryHead_polynomial

theorem exptime_unaryHead : Complexity.EXPTIME .binary (natLanguage unaryHead) :=
  exptime_natLanguage unaryHead_exponential

end Silmaril.Computability.Pds.RawClass

end
