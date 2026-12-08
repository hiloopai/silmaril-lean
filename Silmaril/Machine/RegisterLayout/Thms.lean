module

public import Silmaril.Machine.RegisterLayout.Defs
import Silmaril.Proofs.Machine.RegisterLayout.Basic

/-!
# Laws of finite named register layouts

* **Renamings.** `Rename.id_apply`, `Rename.comp_apply`, `Rename.ofNames_apply`; the category
  laws of `Layout` hold by definition.
* **Frames of renamings.** `frame_get` (selection through a renaming is selection of the renamed
  register); `frame_put_image` (a put sets every renamed register); `frame_put_of_not_image`
  (a put keeps every added register).
* **Functoriality.** `frame_id`, `frame_comp`: the identity renaming gives the identity frame,
  and a composite renaming gives the composite frame (`RegisterFrame.comp`, outer first).
* **Update.** `frame_lift_update`: updating register `r` through the frame of `f` is updating
  `f r` in the larger layout. `frame_get_update_image`, `frame_get_update_of_not_image`:
  selecting after an update in the larger layout.
* **Untouched registers.** `frame_lift_of_not_image` and `frame_liftM_of_not_image`: every
  outcome of a lifted step keeps every added register.
* **Cells and aliases.** `cell_put_of_ne`, `view_put_of_ne`: writing one cell, or an alias of it,
  keeps every other cell. `frame_comp_cell` (naturality of selection): the cell `r` of `m`
  seen through the frame of `f` is the cell `f r` of `m'`, up to the transport along
  `kind_eq`; `frame_comp_view` is the same for aliases.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterLayout

universe u v w

variable {Name : Type u} {Kind : Type w} [DecidableEq Name] {V : Kind → Type v}
variable {m m' m'' : Finmap (fun _ : Name => Kind)}

/-! ## Renamings -/

@[simp] theorem Rename.id_apply (r : Reg m) : Rename.id m r = r := rfl

@[simp] theorem Rename.comp_apply (f : Rename m m') (g : Rename m' m'') (r : Reg m) :
    f.comp g r = g (f r) := rfl

@[simp] theorem Rename.ofNames_apply (g : Name → Name)
    (hkind : ∀ r : Reg m, m'.lookup (g r.1) = m.lookup r.1)
    (hinj : ∀ a b : Reg m, g a.1 = g b.1 → a = b) (r : Reg m) :
    (Rename.ofNames g hkind hinj r).1 = g r.1 := rfl

theorem Rename.comp_assoc {m''' : Finmap (fun _ : Name => Kind)} (f : Rename m m')
    (g : Rename m' m'') (h : Rename m'' m''') : (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- A renamed register is in the image. -/
theorem Rename.inImage_apply (f : Rename m m') (r : Reg m) : f.InImage (f r) := ⟨r, rfl⟩

/-! ## Frames of renamings -/

/-- Selection through a renaming is selection of the renamed register. -/
@[simp] theorem frame_get (f : Rename m m') (x : RegisterSubset V m') (r : Reg m) :
    (frame V f).get x r = cast (congrArg V (f.kind_eq r)) (x (f r)) := rfl

/-- A put through the frame sets every renamed register. -/
theorem frame_put_image (f : Rename m m') (x : RegisterSubset V m') (y : RegisterSubset V m)
    (r : Reg m) :
    (frame V f).put x y (f r) = cast (congrArg V (f.kind_eq r)).symm (y r) :=
  Proofs.Machine.RegisterLayout.frame_put_image f x y r

/-- A put through the frame keeps every added register. -/
theorem frame_put_of_not_image (f : Rename m m') (x : RegisterSubset V m')
    (y : RegisterSubset V m) {r' : Reg m'} (h : ¬ f.InImage r') :
    (frame V f).put x y r' = x r' :=
  Proofs.Machine.RegisterLayout.frame_put_of_not_image f x y h

/-! ## Functoriality -/

/-- The identity renaming frames every register. -/
@[simp] theorem frame_id : frame V (Rename.id m) = RegisterFrame.id (RegisterSubset V m) :=
  Proofs.Machine.RegisterLayout.frame_id

/-- The frame of a composite renaming is the composite frame. -/
theorem frame_comp (f : Rename m m') (g : Rename m' m'') :
    frame V (f.comp g) = (frame V g).comp (frame V f) :=
  Proofs.Machine.RegisterLayout.frame_comp f g

/-! ## Cells and aliases -/

@[simp] theorem cell_get (r : Reg m) (x : RegisterSubset V m) : (cell V m r).get x = x r := rfl

@[simp] theorem cell_put (r : Reg m) (x : RegisterSubset V m) (a : V (kind m r)) :
    (cell V m r).put x a = Function.update x r a := rfl

/-- Writing one cell keeps every other cell. -/
theorem cell_put_of_ne {r r' : Reg m} (h : r' ≠ r) (x : RegisterSubset V m) (a : V (kind m r)) :
    (cell V m r).put x a r' = x r' := Function.update_of_ne h _ _

/-- Writing through an alias of a cell keeps every other cell. -/
theorem view_put_of_ne {W : Type v} {r r' : Reg m} (v : RegisterFrame (V (kind m r)) W)
    (h : r' ≠ r) (x : RegisterSubset V m) (w : W) : (view V m r v).put x w r' = x r' :=
  cell_put_of_ne h x _

/-- **Naturality of selection**: the cell `r` seen through the frame of `f` is the cell `f r`,
up to the transport of its value along `kind_eq`. -/
theorem frame_comp_cell (f : Rename m m') (r : Reg m) :
    (frame V f).comp (cell V m r) =
      (cell V m' (f r)).comp (isoFrame (Equiv.cast (congrArg V (f.kind_eq r)))) :=
  Proofs.Machine.RegisterLayout.frame_comp_cell f r

/-- An alias of `r` seen through the frame of `f` is the same alias of `f r`. -/
theorem frame_comp_view {W : Type v} (f : Rename m m') (r : Reg m)
    (v : RegisterFrame (V (kind m r)) W) :
    (frame V f).comp (view V m r v) =
      view V m' (f r) ((isoFrame (Equiv.cast (congrArg V (f.kind_eq r)))).comp v) :=
  congrArg (·.comp v) (frame_comp_cell f r)

/-! ## Update -/

/-- **Update through a renaming**: updating `r` through the frame of `f` is updating `f r`. -/
theorem frame_lift_update (f : Rename m m') (r : Reg m) (a : V (kind m r))
    (x : RegisterSubset V m') :
    (frame V f).lift (fun y => Function.update y r a) x =
      Function.update x (f r) (cast (congrArg V (f.kind_eq r)).symm a) :=
  congrArg (fun L => RegisterFrame.put L x a) (frame_comp_cell (V := V) f r)

/-- Updating a renamed register, then selecting, is selecting, then updating. -/
theorem frame_get_update_image (f : Rename m m') (x : RegisterSubset V m') (r : Reg m)
    (a : V (kind m' (f r))) :
    (frame V f).get (Function.update x (f r) a) =
      Function.update ((frame V f).get x) r (cast (congrArg V (f.kind_eq r)) a) :=
  Proofs.Machine.RegisterLayout.frame_get_update_image f x r a

/-- Updating an added register is invisible through the frame. -/
theorem frame_get_update_of_not_image (f : Rename m m') (x : RegisterSubset V m')
    {r' : Reg m'} (h : ¬ f.InImage r') (a : V (kind m' r')) :
    (frame V f).get (Function.update x r' a) = (frame V f).get x :=
  Proofs.Machine.RegisterLayout.frame_get_update_of_not_image f x h a

/-! ## Untouched (added) registers -/

/-- A total step lifted through the frame keeps every added register. -/
theorem frame_lift_of_not_image (f : Rename m m') (g : RegisterSubset V m → RegisterSubset V m)
    (x : RegisterSubset V m') {r' : Reg m'} (h : ¬ f.InImage r') :
    (frame V f).lift g x r' = x r' :=
  frame_put_of_not_image f x _ h

/-- **Frame preservation**: every outcome of a step lifted through the frame keeps every added
register, for any lawful functor of outcomes. -/
theorem frame_liftM_of_not_image {M : Type u → Type u} [Functor M] [LawfulFunctor M]
    {V : Kind → Type u} (f : Rename m m') (g : RegisterSubset V m → M (RegisterSubset V m))
    (x : RegisterSubset V m') {r' : Reg m'} (h : ¬ f.InImage r') :
    (fun t => t r') <$> (frame V f).liftM g x = (fun _ => x r') <$> g ((frame V f).get x) :=
  (comp_map _ _ _).symm.trans
    (congrArg (· <$> _) (funext fun _ => frame_put_of_not_image f x _ h))

end Silmaril.Machine.RegisterLayout
