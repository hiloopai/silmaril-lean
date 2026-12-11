module

public import Silmaril.Logic.Lem.Recursion.Iteration.Retained
public import Silmaril.Logic.Lem.CrossTarget.Compound.Check
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.Iteration

/-! # Comparing the actual dictionary-qualified recursive installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Core Elaboration Recursion.Iteration

variable {D : TypeModel} {F : Fragment} {n : Nat} {d a : Ty n} {k : Recursion.Iteration.Kind}

/-- For the unbounded kind this includes the designated completion on
inputs without a terminating trace. No termination premise. -/
theorem implements_iff (p : Kernel F d a) (M : Model F) (δ : TyEnv n) (q : k.Supply)
    (v : Val δ (.arr d (k.type a))) :
    p.Implements M δ k v ↔ v = fun dm => p.solution M δ dm k q :=
  ⟨fun h => Proofs.outcomes M M δ p p h (p.implements M δ q) (fun _ _ => rfl),
    fun h => h.symm ▸ p.implements M δ q⟩

variable {l r : World} {key : Key}

/-- Stop and next include the local dictionary. Agreement on these
open terms determines the whole curried function for either kind. -/
theorem iteration_eq (e : l.types = r.types) (x : InstalledFor k l key d a) (y : InstalledFor k r key d a)
    (test : Compound.Agree e x.kernel.stop y.kernel.stop)
    (step : Compound.Agree e x.kernel.next y.kernel.next) :
    HEq (l.runtime _ x.sym) (r.runtime _ y.sym) :=
  Proofs.iteration e x y test step

/-- No source name is resolved again. Only certified rewrites and
pairs of symbols already known to agree can discharge the checks. -/
def iteration? {u v} (left : Extension u l) (right : Extension v r)
    (pairs : List (Compound.Pair l r)) (types : l.types = r.types)
    (kind : Recursion.Iteration.Kind) (subject : Key) (dict state : Ty n) (passes := 0) (keep : List Key := []) :
    Option (Compound.Registered l r subject) := do
  let x ← retainedFor? kind subject dict state left
  let y ← retainedFor? kind subject dict state right
  let test ← Compound.term? pairs types x.kernel.stop y.kernel.stop passes keep
  let step ← Compound.term? pairs types x.kernel.next y.kernel.next passes keep
  return ⟨⟨_, x.sym, y.sym, iteration_eq types x y test.down step.down⟩, x.found, y.found⟩

end Silmaril.Logic.Lem.CrossTarget.Scheduled
