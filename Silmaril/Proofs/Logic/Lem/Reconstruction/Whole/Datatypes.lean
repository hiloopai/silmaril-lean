module

public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
open Elaboration

theorem datatype {t w s l ds p} (a : Standard.Prepared t) (hr : w.rules = some a.rules)
    (i : CheckedInstallation w s ⟨l, .types ds⟩ p)
    (localPath : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    Datatype.Adapter.Declaration a.groups w.frame s ⟨l, .types ds⟩ p i.world.frame := by
  obtain ⟨r, e, h⟩ := i.justified
  have same : r = a.rules := Option.some.inj (e.symm.trans hr)
  subst r
  refine a.datatypeDecl (h.imp_right fun ⟨cs, k, _⟩ => ⟨cs, k⟩) ?_ (fun eq => (localPath.2 eq).elim)
  intro x c _ bad
  cases bad with
  | intro eq => exact localPath.1 eq

end Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
