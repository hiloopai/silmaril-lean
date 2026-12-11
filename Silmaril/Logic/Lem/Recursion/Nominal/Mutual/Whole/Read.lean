module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Read

/-! # Checking whole scripts with nominal recursion and datatype allocations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Elaboration Reconstruction.Whole
variable {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules} {t : Surface.Target}
    {want : Elaboration.Key → Bool} {w : World} {s : Scope} {d : Surface.Decl} {p : Publication}

/-- Callback for Reader.install, also usable in larger policies. The
erased proof uses the already saved source evidence. No new inference. -/
def install? (owner : Written.Owns P r want) (hr : w.rules = some r)
    (i : CheckedInstallation w s d p) : Option (PLift (Ready P r.target i.extension s d p)) :=
  match d, i with
  | ⟨_, .value (.recursive ts bs)⟩, i =>
    if h : p.schemeKeys ≠ [] ∧ (p.values.map s.key).any want then
      some ⟨authorized owner hr i.justified ⟨⟨ts, bs, rfl⟩, h⟩⟩
    else none
  | _, _ => none

/-- Cover datatype allocations and selected nominal equations in one
script. Definitions and claims can use the ordinary expression reader. -/
def profile (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Profile :=
  { Profile.ordinary with install := Contract.union (contract P t) (Datatypes.contract P) }

def alignment (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Alignment (profile P t) where
  code := Alignment.ordinary.code
  ok := Alignment.ordinary.ok
  install := fun {_ _ f s d p} x => Matches P t x ∨
    ∃ auth : Datatypes.contract P f s d p x.plan, Datatypes.law P ⟨x.plan, auth, x.trees⟩

theorem datatype (a : Standard.Prepared t) {l ds} (hr : w.rules = some ((Written.rules a.groups t want).union a.rules rfl))
    (i : CheckedInstallation w s ⟨l, .types ds⟩ p) (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    Datatype.Adapter.Declaration a.groups w.frame s ⟨l, .types ds⟩ p i.world.frame :=
  Proofs.datatype a hr i path

def reader (a : Standard.Prepared t) (want : Elaboration.Key → Bool := fun _ => true) :
    Reader (alignment a.groups t) (some ((Written.rules a.groups t want).union a.rules rfl)) where
  expression := (Reader.ordinary (some ((Written.rules a.groups t want).union a.rules rfl))).expression
  install {_ s d _} hr i :=
    match d, i with
    | ⟨_, .types _⟩, i =>
      if path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"] then
        some ⟨by
          obtain ⟨x, law⟩ := Datatypes.certificate i.extension (datatype a hr i path)
          exact ⟨⟨x.plan, .inr x.authorized, x.trees⟩, .inr ⟨x.authorized, law⟩⟩⟩
      else none
    | _, i => (install? (.adapterFor a want) hr i).map fun ⟨ok⟩ => ⟨by
        obtain ⟨x, law⟩ := ok.include (C := (profile a.groups t).install) (fun _ => Or.inl)
        exact ⟨x, .inl law⟩⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
