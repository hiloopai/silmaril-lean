module

public import Silmaril.Calculi.ForspCategory.TreeInstitution.Defs

/-! # Transport a permitted path through a weak trace inclusion -/

public section
namespace Silmaril.Calculi.ForspCategory.Proofs

open Forsp ForspITree Elgot

variable {S D P W X : Type} {spec : PrimSpec S D P W} {t u : Open S D P W X} {x : X}

/-- Follow exactly the same permitted replies in the larger tree. -/
theorem returns_mono (le : ITree.TraceLE t u) (ret : Returns spec t x) : Returns spec u x := by
  induction ret using Relation.ReflTransGen.head_induction_on generalizing u with
  | refl =>
    have hu := le (.result x) (ITree.out_ret x)
    have eq : u = ITree.ret x := ITree.out_injective (hu.trans (ITree.out_ret x).symm)
    exact eq.symm ▸ .refl
  | head hs _ ih =>
    obtain ⟨p, st, k, r, rfl, hr, rfl⟩ := hs
    let e := Event.prim p st
    obtain ⟨l, hl⟩ := le (.request e) (ITree.hasTrace_vis_request e k)
    have eq : u = ITree.vis e l := ITree.out_injective (hl.trans (ITree.out_vis e l).symm)
    subst u
    apply returns_vis.mpr
    refine ⟨r, hr, ih ?_⟩
    intro path hp
    exact (ITree.hasTrace_vis_exchange_iff e l r path).mp
      (le (.exchange e r path) ((ITree.hasTrace_vis_exchange_iff e k r path).mpr hp))

end Silmaril.Calculi.ForspCategory.Proofs
