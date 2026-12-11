module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle

/-! # Primitive-input readers under both library supplements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written

/-- The plain policy needs no extra rule for the guarded source. -/
theorem Governed.ofSource {r : Elaboration.Rules} (h : ∀ ts bs, Source.Governed r (.value (.recursive ts bs))) :
    Governed r :=
  ⟨fun _ _ _ ts bs _ _ a => .inr ((h ts bs).1 _ _ _ _ _ a),
   fun _ _ _ ts bs _ _ _ a => (h ts bs).2 _ _ _ _ _ _ a⟩

theorem Governed.standard {t} (p : Lem.Standard.Prepared t) : Governed p.rules :=
  .ofSource p.governsRecursion

theorem Governed.ordered (p : Lem.Standard.Prepared .hol) (arb : Library.Collections.Ordered.Arbitrary) :
    Governed (Library.Collections.Ordered.policy p arb) :=
  .ofSource (Written.ordered p arb)

theorem Governed.unfoldr {r : Elaboration.Rules} (h : Governed r) :
    Governed ((Library.Lists.Unfoldr.rules r.target).union r rfl) :=
  ⟨fun w s l ts bs p v a => a.elim Or.inl (h.1 w s l ts bs p v),
   fun w s l ts bs p v cs a => a.elim False.elim (h.2 w s l ts bs p v cs)⟩

namespace Inputs
open Elaboration Development Library.Lists
open Reconstruction.Whole (InstallReader)
open Lem.Standard.Denotation.Whole (inputLaw)

/-- Check the history of this job against the same trees supplied by
a local or a file-wide reader. -/
def justify? {t w s d p} (i : CheckedInstallation w s d p)
    (trees : ∃ x : Reconstruction.Whole.Installation (contract t) i.extension s d p, law t x) :
    Option (PLift (∃ x : Reconstruction.Whole.Installation (contract t) i.extension s d p,
      inputLaw pinned (meaning t) x)) := do
  let ⟨std⟩ ← Source.Written.Inputs.check? i.extension s d
  if ok : Unfoldr.selected s d.val → (i.world.bodyAt Unfoldr.key).isNone then
    return ⟨trees.elim fun x h => ⟨x, lift x h std (fun k => Option.isNone_iff_eq_none.mp (ok k))⟩⟩
  else none

def reader {t r} (R : InstallReader (law t) r) : InstallReader (inputLaw pinned (meaning t)) r :=
  fun hr i => (R hr i).bind fun h => justify? i h.down

def standardReader {t} (p : Lem.Standard.Prepared t) :
    InstallReader (inputLaw pinned (meaning t)) (some ((Unfoldr.rules t).union p.rules rfl)) :=
  reader (Written.standardReader p)

def orderedReader (p : Lem.Standard.Prepared .hol) (arb : Library.Collections.Ordered.Arbitrary) :
    InstallReader (inputLaw pinned (meaning .hol))
      (some ((Unfoldr.rules .hol).union (Library.Collections.Ordered.policy p arb) rfl)) :=
  reader (Written.orderedReader p arb)

/-- Prepend to the bundle for the actual component. The installation
supplies the checked arm premises of the active expression policy. -/
def bundle (r : Elaboration.Rules) (D : Core.TypeModel) (g : Governed r) : Reconstruction.Whole.Bundle (some r) D :=
  .ofInstall (InstallReader.atTypes (reader (Written.reader r g)) D)

end Inputs
end Silmaril.Logic.Lem.Recursion.Unfold.Written
