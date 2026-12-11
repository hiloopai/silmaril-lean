module

public import Silmaril.Logic.Lem.Library.Word.Compatibility.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Library.Word.Compatibility.Proofs
open Core Elaboration

variable {w : World} {k : Key} {t : Surface.Target} (p : Standard.Prepared t)
  {r : Rules} {fs : List Surface.File} (b : DevelopmentWith r p.types fs)

private theorem flip_eq {T : TypeModel} (h : w.types = T)
    {op : Key} (f : Binding w k) (g : Binding w op)
    (saved : @Term.value _ w.types _ _ w.runtime (flipped g) = f.value) :
    w.runtimeAt h _ f.sym Fin.elim0 =
      fun count x => w.runtimeAt h _ g.sym Fin.elim0 x count := by
  cases h
  exact congrFun saved.symm Fin.elim0

theorem equation {o : Shift} (f : Shallow.Value b k ⟨0, ty⟩)
    (g : Binding b.world (shift o).key) (policy : Delegates p r)
    (supplied : b.files.jobs.any (Agreement.declares t (shift o)))
    (saved : @Term.value _ b.world.types _ _ b.world.runtime (flipped g) = b.world.runtime _ f.symbol) :
    ∀ count x, read p b f count x = o.run x count.toNat := by
  obtain ⟨j, hj, hs⟩ := List.any_eq_true.mp supplied
  unfold Agreement.declares at hs
  split at hs
  · obtain ⟨rfl, key⟩ := of_decide_eq_true hs
    obtain ⟨_, hd, c, found, law⟩ := p.wordIn b hj key (fun w v => policy w _ _ _ _ _ v ⟨o, key, rfl⟩)
    cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans g.found))).2
    intro count x
    exact (congrFun (congrFun (flip_eq hd ⟨f.symbol, f.found⟩ g saved) count) x).trans
      (congrFun (congrFun (law Fin.elim0) x) count)
  · cases hs

end Silmaril.Logic.Lem.Library.Word.Compatibility.Proofs
