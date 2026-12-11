module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Whole
public import Silmaril.Logic.Lem.Recursion.Source.Written.Read
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Curried.Install

/-! # Composable reader of selected recursive function jobs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Reconstruction
open Elaboration (World Scope Extension Publication)
variable {w v : World} {s : Scope} {b : Source.Binding} {pub : Publication}
  {span : Surface.Span} {ts : Surface.Targets} (f : Extension w v)

/-- In a larger policy, isolate the exact step with its checked operands. -/
theorem step_job {t cs} (std : Standard w.frame) (ok : readable w.frame v.frame s b)
    (st : Step t w.frame s (decl span ts [b]) pub v.frame cs)
    (checked : ∀ c ∈ cs, c.Lowered (w := w)) :
    ∃ x : Whole.Installation (all t) f s (decl span ts [b]) pub, Matches t x :=
  Proofs.step f std ok st checked

theorem job {r} (hr : w.rules = some r) (only : Governed r (.value (.recursive ts [b])))
    (ok : readable w.frame v.frame s b) (auth : Authorized w v s (decl span ts [b]) pub) :
    ∃ x : Whole.Installation (all r.target) f s (decl span ts [b]) pub, Matches r.target x :=
  Proofs.job f ok hr only auth

/-- Several clauses can export just one name. The joined list-fold
rule would retain a saved body, unlike an interpreted group. -/
theorem several {r bs} (hr : w.rules = some r) (only : Governed r (.value (.recursive ts bs)))
    (more : 1 < bs.length) (absent : ∀ name ∈ pub.values, (v.frame.bodyAt (s.key name)).isNone)
    (auth : Authorized w v s (decl span ts bs) pub) :
    ∃ x : Whole.Installation (all r.target) f s (decl span ts bs) pub, Matches r.target x :=
  Proofs.several f hr only more absent auth

def reader (r : Elaboration.Rules) (only : ∀ ts bs, Governed r (.value (.recursive ts bs))) :
    Whole.InstallReader (C := all r.target) (Matches r.target) (some r) :=
  fun {w s d p} hr i => match d, i with
    | ⟨_, .value (.recursive ts [b])⟩, i =>
      if ok : readable w.frame i.world.frame s b then
        some ⟨job i.extension hr (only ts [b]) ok i.justified⟩
      else none
    | ⟨_, .value (.recursive ts bs)⟩, i =>
      if ok : 1 < bs.length ∧ ∀ n ∈ p.values, (i.world.frame.bodyAt (s.key n)).isNone then
        some ⟨several i.extension hr (only ts bs) ok.1 ok.2 i.justified⟩
      else none
    | _, _ => none

def standardReader {t} (p : Lem.Standard.Prepared t) :
    Whole.InstallReader (C := all t) (Matches t) (some p.rules) :=
  reader p.rules p.governsRecursion

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
