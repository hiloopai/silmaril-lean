module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Cover checked numeric jobs in the common whole-file reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (World CheckedInstallation)
open Reconstruction.Whole (Profile Alignment)
variable {t : Surface.Target}

/-- The dispatcher inspects the declaration kind and publication only.
Its proof uses the policy justification of this very installation. -/
def read? (a : Standard.Prepared t) {w : World} {s d p}
    (hr : w.rules = some a.rules) (i : CheckedInstallation w s d p) :
    Option (PLift (Ready t a.types i.extension s d p)) :=
  if ok : site d p then some ⟨of_authorized a i.extension hr i.justified ok⟩ else none

theorem read_iff (a : Standard.Prepared t) {w : World} {s d p}
    (hr : w.rules = some a.rules) (i : CheckedInstallation w s d p) :
    (read? a hr i).isSome ↔ site d p := by
  unfold read?; split <;> simp_all

def profile (a : Standard.Prepared t) : Profile := { Profile.ordinary with install := contract t a.types }

def alignment (a : Standard.Prepared t) : Alignment (profile a) :=
  ⟨Alignment.ordinary.code, Alignment.ordinary.ok, Matches t a.types⟩

/-- For mixed developments use `read?` and `Ready.includeIn` in the
containing reader's installation callback. -/
def reader (a : Standard.Prepared t) : Reconstruction.Whole.Reader (alignment a) (some a.rules) where
  expression := (Reconstruction.Whole.Reader.ordinary (some a.rules)).expression
  install hr i := read? a hr i

end Silmaril.Logic.Lem.Numeric.Source.Whole
