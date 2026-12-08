module

public import Silmaril.Machine.RegisterLayout.Defs

/-!
# Proofs: frames of layout renamings

Pointwise behaviour of `RegisterLayout.frame`, its functoriality, and the naturality of single
register cells; restated in `Silmaril/Machine/RegisterLayout/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterLayout

open Silmaril.Machine
open Silmaril.Machine.RegisterLayout

universe u v w

variable {Name : Type u} {Kind : Type w} [DecidableEq Name] {V : Kind → Type v}
variable {m m' m'' : Finmap (fun _ : Name => Kind)}

theorem frame_get (f : Rename m m') (x : RegisterSubset V m') (r : Reg m) :
    (frame V f).get x r = cast (congrArg V (f.kind_eq r)) (x (f r)) := rfl

theorem frame_put_image (f : Rename m m') (x : RegisterSubset V m') (y : RegisterSubset V m)
    (r : Reg m) :
    (frame V f).put x y (f r) = cast (congrArg V (f.kind_eq r)).symm (y r) := by
  show (RegisterFrame.subset _ f.InImage).put x _ (f r) = _
  rw [RegisterFrame.subset_put_of_mem _ _ _ _ ⟨r, rfl⟩]
  exact Equiv.piCongrLeft_apply_apply (P := fun r' : Set.range f.embedding => V (kind m' r'.1))
    (e := f.embedding.toEquivRange) _ r

theorem frame_put_of_not_image (f : Rename m m') (x : RegisterSubset V m')
    (y : RegisterSubset V m) {r' : Reg m'} (h : ¬ f.InImage r') :
    (frame V f).put x y r' = x r' :=
  RegisterFrame.subset_put_of_not_mem _ _ _ _ h

theorem frame_id : frame V (Rename.id m) = RegisterFrame.id (RegisterSubset V m) :=
  RegisterFrame.ext rfl (funext fun x => funext fun y => funext fun r =>
    frame_put_image (Rename.id m) x y r)

theorem frame_comp (f : Rename m m') (g : Rename m' m'') :
    frame V (f.comp g) = (frame V g).comp (frame V f) := by
  refine RegisterFrame.ext (funext fun x => funext fun r => ?_)
    (funext fun x => funext fun y => funext fun r'' => ?_)
  · rw [RegisterFrame.comp_get, frame_get, frame_get, frame_get, cast_cast]
    rfl
  · by_cases hg : g.InImage r''
    · obtain ⟨r', rfl⟩ := hg
      by_cases hf : f.InImage r'
      · obtain ⟨r, rfl⟩ := hf
        rw [RegisterFrame.comp_put, frame_put_image g, frame_put_image f]
        exact (frame_put_image (f.comp g) x y r).trans (by rw [cast_cast]; rfl)
      · rw [RegisterFrame.comp_put, frame_put_image g, frame_put_of_not_image f _ _ hf,
          frame_get, cast_cast, cast_eq]
        refine frame_put_of_not_image _ _ _ ?_
        rintro ⟨r, hr⟩
        exact hf ⟨r, g.injective hr⟩
    · rw [RegisterFrame.comp_put, frame_put_of_not_image g _ _ hg]
      refine frame_put_of_not_image _ _ _ ?_
      rintro ⟨r, rfl⟩
      exact hg ⟨f r, rfl⟩

theorem frame_comp_cell (f : Rename m m') (r : Reg m) :
    (frame V f).comp (cell V m r) =
      (cell V m' (f r)).comp (isoFrame (Equiv.cast (congrArg V (f.kind_eq r)))) := by
  refine RegisterFrame.ext rfl (funext fun x => funext fun a => funext fun r'' => ?_)
  show (frame V f).put x (Function.update ((frame V f).get x) r a) r'' =
    Function.update x (f r) (cast (congrArg V (f.kind_eq r)).symm a) r''
  by_cases hr : f.InImage r''
  · obtain ⟨r₀, rfl⟩ := hr
    rw [frame_put_image]
    by_cases h : r₀ = r
    · subst h
      simp
    · rw [Function.update_of_ne h, Function.update_of_ne (f.injective.ne h), frame_get, cast_cast,
        cast_eq]
  · rw [frame_put_of_not_image _ _ _ hr, Function.update_of_ne]
    rintro rfl
    exact hr ⟨r, rfl⟩

theorem frame_get_update_image (f : Rename m m') (x : RegisterSubset V m') (r : Reg m)
    (a : V (kind m' (f r))) :
    (frame V f).get (Function.update x (f r) a) =
      Function.update ((frame V f).get x) r (cast (congrArg V (f.kind_eq r)) a) := by
  funext r₀
  rw [frame_get]
  by_cases h : r₀ = r
  · subst h
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne (f.injective.ne h), frame_get]

theorem frame_get_update_of_not_image (f : Rename m m') (x : RegisterSubset V m')
    {r' : Reg m'} (h : ¬ f.InImage r') (a : V (kind m' r')) :
    (frame V f).get (Function.update x r' a) = (frame V f).get x := by
  funext r₀
  rw [frame_get, frame_get, Function.update_of_ne fun e => h ⟨r₀, e⟩]

end Silmaril.Proofs.Machine.RegisterLayout
