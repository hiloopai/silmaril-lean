module

public import Silmaril.Logic.Lem.Datatype.Source.Whole.Matching
import Silmaril.Proofs.Logic.Lem.Datatype.Source.Whole.Jobs

/-! # Matched type jobs and complete developments of type declarations -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Whole
open Elaboration Reconstruction Reconstruction.Whole
variable {w v : World} {P : Adapter.Prepared} {r : Rules} {js : List Job} {E : Reconstruction.Whole.Profile}

theorem group {t} {j : Job} (h : isGroup j) : Owns P (P.rules t) j :=
  Proofs.group h

/-- An individual row may be surrounded by any other declarations. -/
theorem row_ready (A : Alignment E) (c : Code w js v) (hr : w.rules = some r) (i : Fin js.length)
    (g : Owns P r (js.get i)) : ∃ x, (row (eraseCode c) i).Matches (alignment P A) x :=
  Proofs.row_ready A c hr i g

theorem batch {t reg fs} (A : Alignment E) (b : Build t reg w fs) (hr : w.rules = some r)
    (all : ∀ j ∈ b.files.jobs, Owns P r j) :
    ∃ x : BatchTree (profile P E) t fs (eraseBuild b), x.Matches (alignment P A) :=
  (build_ready_iff b).mp (Proofs.ready A b.files hr all)

end Silmaril.Logic.Lem.Datatype.Source.Whole
