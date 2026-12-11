module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Read

/-! # Checking whole scripts with nominal recursion and datatype allocations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Elaboration Reconstruction.Whole
variable {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules} {t : Surface.Target}
    {want : Elaboration.Key → Bool} {w : World} {s : Scope} {d : Surface.Decl} {p : Publication}

/-- Callback for Reader.install, also usable in larger policies. The
erased proof uses the already saved source evidence. No new inference. -/
def install? (owner : Written.Owns P r want) :
    InstallReader (Matches P r.target (C := contract P r.target)) (some r) :=
  fun {_ s d p} hr i =>
    match d, i with
    | ⟨_, .value (.recursive ts bs)⟩, i =>
      if h : p.schemeKeys ≠ [] ∧ (p.values.map s.key).any want then
        some ⟨authorized owner hr i.justified ⟨⟨ts, bs, rfl⟩, h⟩⟩
      else none
    | _, _ => none

/-- Cover datatype allocations and selected nominal equations in one
script. Definitions and claims use the ordinary expression reader. -/
def profile (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Profile :=
  (Datatypes.profile P).union (contract P t)

def alignment (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Alignment (profile P t) :=
  (Datatypes.alignment P).union (Matches P t)

theorem datatype (a : Standard.Prepared t) {l ds} (hr : w.rules = some ((Written.rules a.groups t want).union a.rules rfl))
    (i : CheckedInstallation w s ⟨l, .types ds⟩ p) (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    Datatype.Adapter.Declaration a.groups w.frame s ⟨l, .types ds⟩ p i.world.frame :=
  Proofs.datatype a hr i path

/-- In this composed policy the nominal rules cannot authorize type
headers. Reuse the Standard allocation and continuation laws. -/
def datatypeReader (a : Standard.Prepared t) (want : Elaboration.Key → Bool) :
    Reader (Datatypes.alignment a.groups) (some ((Written.rules a.groups t want).union a.rules rfl)) where
  expression := (Reader.ordinary (some ((Written.rules a.groups t want).union a.rules rfl))).expression
  install {_ s d _} hr i :=
    match d, i with
    | ⟨_, .types _⟩, i =>
      if path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"] then
        some ⟨Datatypes.certificate i.extension (datatype a hr i path)⟩
      else none
    | _, _ => none

def reader (a : Standard.Prepared t) (want : Elaboration.Key → Bool := fun _ => true) :
    Reader (alignment a.groups t) (some ((Written.rules a.groups t want).union a.rules rfl)) :=
  (datatypeReader a want).union (install? (.adapterFor a want))

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
