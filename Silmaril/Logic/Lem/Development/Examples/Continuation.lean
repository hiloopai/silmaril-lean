module

public import Silmaril.Logic.Lem.Development.Continuation.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Shallow.Examples
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Preserve native proofs and refutations when linking another client -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples.Continuation
open Shallow
open Shallow.Examples (project yes no yes_holds no_false)

def further := lem_files% ["more.lem" => "import Client let b = Client.neg false assert q : b"]
def result := lem_after% project further {}

theorem extends_project : Continues project.development result.development :=
  linkAfter_continues (further.after_ok project (by decide +kernel))

def positive := lem_claim% result.development ["Client", "yes"]
def negative := lem_claim% result.development ["Client", "no"]

-- Avoid reducing the checker while comparing the sentence types.
attribute [local irreducible] result

theorem valid : (hol.I.obj (adapted result.development)).Entails ∅
    (ToHOL.sentence (assertion positive.claim)) :=
  (native_target_iff positive (toHOL.ρ.app _) (hol_expansive _)).mp
    ((extends_project.native_iff yes positive).mp yes_holds)

theorem invalid : ¬ (hol.I.obj (adapted result.development)).Entails ∅
    (ToHOL.sentence (assertion negative.claim)) :=
  fun h => no_false ((extends_project.native_iff no negative).mpr
    ((native_target_iff negative (toHOL.ρ.app _) (hol_expansive _)).mpr h))

end Silmaril.Logic.Lem.Development.Examples.Continuation
