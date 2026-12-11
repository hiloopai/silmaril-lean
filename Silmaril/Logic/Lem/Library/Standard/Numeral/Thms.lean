module

public import Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
import Silmaril.Proofs.Logic.Lem.Library.Standard.Numeral

public section
namespace Silmaril.Logic.Lem.Library.Standard.Numeral
open Core Elaboration
variable {t : Surface.Target} {ss : Sources}

theorem number_eq (d : Standard.Linked t ss) (ref : Shallow.Value d.development op.key op.scheme)
    (key : ref.key = op.key) (ok : d.development.files.jobs.any publishes)
    (pre : Prefix d) (τ δ : TyEnv 0) (k : Nat) :
    number d ref pre τ δ k = k :=
  Proofs.number_eq d ref key ok pre τ δ k

end Silmaril.Logic.Lem.Library.Standard.Numeral
