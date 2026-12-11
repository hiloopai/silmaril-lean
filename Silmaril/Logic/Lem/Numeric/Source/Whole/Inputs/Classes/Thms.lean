module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Classes.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Whole.Inputs.Classes

/-! # Numeric and class admission on the actual mixed installation -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (World Extension Scope Publication)
open Reconstruction.Whole (Installation Plan)
open Standard.Denotation.Whole (inputLaw)
open Development (pinned)
variable {t : Surface.Target} {T : Core.TypeModel} {w v : World}
  {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

variable {k : Plan d} {r : Elaboration.Rules} {inc : Elaboration.Component (Classes.Adapter.rules t) r T}
  {L : Classes.Reconstruction.Whole.Profile r T}

/-- A class or instance has a separate declaration kind. A qualified
ordinary value cannot publish a numeric family, even if the result
carriers of two specializations happen to coincide. -/
theorem disjoint_classes (h : contract t T f s d p k) :
    ¬ Reconstruction.Whole.Contract.union (Classes.Reconstruction.Declarations.contract inc)
      (Classes.Reconstruction.Whole.contractWith inc L) f s d p k :=
  Proofs.disjoint_classes h

namespace WithClasses
variable (a : Standard.Prepared t)

/-- Every applicable semantic obligation holds for the same operands.
The converse makes the pinned input test exact. -/
theorem input_iff (i : Installation (contract a) f s d p) :
    inputLaw pinned (interpretation a) i ↔ law a i :=
  Proofs.both a i

theorem justified {target reg fs} (b : Elaboration.Build target reg w fs)
    (h : Reconstruction.Whole.ChainReady (Clients.alignment a (law a)) (Reconstruction.eraseFiles b.files)) :
    Standard.Denotation.Whole.Justified (Clients.alignment a (law a)) (interpretation a) b pinned :=
  Standard.Denotation.Whole.aligned h (fun i => (input_iff a i).mpr)

end WithClasses
end Silmaril.Logic.Lem.Numeric.Source.Whole
