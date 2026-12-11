module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Thms

/-! # Lift matched recursive jobs to Standard's primitive-input law -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
open Elaboration Development Reconstruction.Whole
open Lem.Standard.Denotation.Whole (inputLaw)
variable {w v : World} {e : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}
    {t : Surface.Target}

/-- Rank and numeric primitives use the pinned batch. Simple
definitional steps can vary all their imports. -/
def check? (e : Extension w v) (s : Scope) (d : Surface.Decl) :
    Option (PLift (∀ {t p} (x : Reconstruction.Whole.Installation (Curried.all t) e s d p),
      Curried.Matches t x → inputLaw pinned (meaning t) x)) :=
  if batch : installs e then some ⟨fun x => (pinned_iff x batch).mpr⟩
  else match d with
    | ⟨_, .value (.recursive _ [b])⟩ =>
      (addition? (s.key (Source.name b)) e).map fun a => ⟨fun x => added_inputs x pinned rfl a.down⟩
    | _ => none

def reader {r} (R : InstallReader (C := Curried.all t) (Curried.Matches t) r) :
    InstallReader (inputLaw pinned (meaning t)) r := fun {_ s d _} hr i => do
  let ⟨trees⟩ ← R hr i
  let ⟨justify⟩ ← check? i.extension s d
  return ⟨trees.elim fun x h => ⟨x, justify x h⟩⟩

def standardReader (p : Lem.Standard.Prepared t) :
    InstallReader (inputLaw pinned (meaning t)) (some p.rules) :=
  reader (Curried.standardReader p)

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
