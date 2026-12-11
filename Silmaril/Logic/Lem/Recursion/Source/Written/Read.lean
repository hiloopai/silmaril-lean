module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Whole
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Recursion.Source.Standard

/-! # Recognize simultaneous installations in the existing whole-file reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written
open Reconstruction

def profile (t : Surface.Target) : Whole.Profile :=
  { Whole.Profile.ordinary with install := GroupContract t }

def alignment (t : Surface.Target) : Whole.Alignment (profile t) :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, Aligned t⟩

/-- Several exported names exclude all single-function step rules.
The actual installation supplies the frame and authorization proofs.
Decline other jobs rather than guess which erased rule justified them. -/
def reader (r : Elaboration.Rules) (only : ∀ ts bs, Governed r (.value (.recursive ts bs))) :
    Whole.Reader (alignment r.target) (some r) where
  expression := (Whole.Reader.ordinary (some r)).expression
  install {_ _ d p} hr i :=
    match d, i with
    | ⟨_, .value (.recursive ts bs)⟩, i =>
      if many : 1 < p.values.length then
        some ⟨mutual_job i.extension hr (only ts bs) many i.justified⟩
      else none
    | _, _ => none

def standardReader {t} (p : Lem.Standard.Prepared t) : Whole.Reader (alignment t) (some p.rules) :=
  reader p.rules p.governsRecursion

end Silmaril.Logic.Lem.Recursion.Source.Written
