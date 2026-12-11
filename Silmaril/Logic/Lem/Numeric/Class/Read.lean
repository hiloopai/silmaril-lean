module

public import Silmaril.Logic.Lem.Numeric.Class.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms

/-! # Meaning of a numeric method in an actual saved client -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Meaning
open Reconstruction.Expression
open Elaboration (DevelopmentWith Component Rules Key Signature)
variable {t : Surface.Target} {r : Rules} {D : Core.TypeModel} {fs : List Surface.File}
  (inc : Component (rules t) r D) (b : DevelopmentWith r D fs) (k : Key) (sig : Signature)

abbrev Certificate :=
  Read.Definition b k sig (X := fun ns => Form b.world (inc.readNotes b.files.extension.rules_eq) ns sig.params)
    (fun _ => code) (fun _ => ready)

/-- Uses the saved job's namespace. After an override, a different
factory fails the exact comparison. In that case read in the original
prefix or use the proposer at the job's preceding world. -/
def definition? (fuel := 256) (atSite : Option (Adapter.Constrained.Site b.world) := none) : Option (Certificate inc b k sig) :=
  Read.definition? b k sig _ _ (fun ns => (proposer b.world (inc.readNotes b.files.extension.rules_eq) ns atSite).step) fuel

variable {inc b k sig} (u : Certificate inc b k sig)

def denote (δ : Core.TyEnv sig.params.length) :=
  let M := b.world.runtimeAt b.files.extension.types_eq
  u.result.tree.denote M δ (value M δ) (fun i => i.elim0)

theorem lowers : Elaboration.Lowers b.world u.ns sig.params [] Fin.elim0 u.rhs.val sig.result
    (u.value.saved u.available).erase :=
  u.result.lowers (licensed b.files.extension.rules_eq inc.notes inc.rules ready)

theorem denotes (δ : Core.TyEnv sig.params.length) : u.value.apply δ = denote u δ :=
  let h := Read.Mixed.constructorsAt b.world b.files.extension.types_eq b.files.extension.rules_eq
  u.denotes δ (value _ δ) h.1 h.2 (realizes _ δ h.1 ready)

end Silmaril.Logic.Lem.Numeric.Class.Meaning
