module

public import Silmaril.Logic.Lem.Elaboration.World.Defs

/-! # Access to a basis on propositionally equal carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- Put the equality in the refinement on each input symbol. The
homomorphism can then reduce without computing a cast of either
inclusion. Works also for `Basis.onWith` and `Basis.observed`. -/
def Basis.includeAt {D T : TypeModel} {F : Fragment} (M : @Model D F) (kept : D = T)
    {w : World} (hd : w.types = T)
    (i : @Pattern.Includes T _ _ (w.runtimeAt hd) (Basis.on M T).reference) :
    @Pattern.Includes D _ _ (w.runtimeAt (hd.trans kept.symm)) M :=
  letI := T
  let hom : Hom F w.frag := fun sc x => i.hom sc ⟨x, kept⟩
  @Pattern.Includes.mk D _ _ _ _ hom (by
    cases kept
    exact (includeThrough i (Basis.onSelf M)).agrees)

end Silmaril.Logic.Lem.Elaboration
