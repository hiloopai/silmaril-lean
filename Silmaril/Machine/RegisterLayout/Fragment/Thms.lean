module

public import Silmaril.Machine.RegisterLayout.Fragment.Defs

/-!
# Laws of layout fragments

* `frames_obj`, `frames_map`, `LayoutFrag.toFrag_map_frame`, `LayoutCFrag.toCFrag_map_frame`:
  the functors send a renaming to its frame.
* `LayoutFrag.Hom.factor`: every arrow is a promotion followed by a pure reindexing.
* `LayoutFrag.promote_id`, `LayoutFrag.promote_promote`: promotion is functorial in the
  renaming.
* `LayoutFrag.promote_get`: the renamed registers of a promoted step evolve as in the source.
* `LayoutFrag.Hom.sem_of_not_image`, `LayoutFrag.promote_of_not_image`: every outcome of the
  target keeps every added register.
* `LayoutCFrag.forget_toFrag`: forgetting addresses commutes with forgetting names.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterLayout

open CategoryTheory RegisterFragment

universe u w

variable {Name : Type u} {Kind : Type w} [DecidableEq Name]

@[simp] theorem frames_obj (V : Kind → Type u) (X : Layout Name Kind) :
    (frames V).obj X = RegisterSubset V X.regs := rfl

@[simp] theorem frames_map (V : Kind → Type u) {X Y : Layout Name Kind} (f : X ⟶ Y) :
    (frames V).map f = frame V f := rfl

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M] {V : Kind → Type u}

namespace LayoutFrag

@[simp] theorem toFrag_map_frame {X Y : LayoutFrag Name M V} (f : X ⟶ Y) :
    (toFrag.map f).frame = frame V f.rename := rfl

@[simp] theorem toFrag_map_reindex {X Y : LayoutFrag Name M V} (f : X ⟶ Y) :
    (toFrag.map f).reindex = f.reindex := rfl

/-- Every arrow is a promotion along its renaming, followed by a pure reindexing. -/
theorem Hom.factor {X Y : LayoutFrag Name M V} (f : X ⟶ Y) :
    f = promoteHom X f.rename ≫ f.fromPromote := rfl

/-- Promotion along the identity renaming changes nothing. -/
@[simp] theorem promote_id (X : LayoutFrag Name M V) : X.promote (Rename.id X.layout) = X := by
  simp only [promote, frame_id, RegisterFrame.liftM_id_frame]

/-- Promoting twice is promoting along the composite renaming. -/
theorem promote_promote (X : LayoutFrag Name M V) {m' m'' : Finmap (fun _ : Name => Kind)}
    (f : Rename X.layout m') (g : Rename m' m'') :
    (X.promote f).promote g = X.promote (f.comp g) := by
  simp only [promote, frame_comp, RegisterFrame.comp_liftM]

/-- The renamed registers of a promoted step evolve as in the source step. -/
theorem promote_get (X : LayoutFrag Name M V) {m' : Finmap (fun _ : Name => Kind)}
    (f : Rename X.layout m') (j : X.Inst) (x : RegisterSubset V m') :
    (frame V f).get <$> (X.promote f).sem j x = X.sem j ((frame V f).get x) :=
  (comp_map _ _ _).symm.trans
    ((congrArg (· <$> _) (funext ((frame V f).get_put x))).trans (id_map _))

/-- **Frame preservation**: every outcome of the target of an arrow keeps every added
register. -/
theorem Hom.sem_of_not_image {X Y : LayoutFrag Name M V} (f : X ⟶ Y) (j : Y.Inst)
    (x : RegisterSubset V Y.layout) {r' : Reg Y.layout} (h : ¬ f.rename.InImage r') :
    (fun t => t r') <$> Y.sem j x =
      (fun _ => x r') <$> X.sem (f.reindex j) ((frame V f.rename).get x) := by
  rw [f.sem_eq]
  exact frame_liftM_of_not_image f.rename _ x h

/-- Every outcome of a promoted step keeps every added register. -/
theorem promote_of_not_image (X : LayoutFrag Name M V) {m' : Finmap (fun _ : Name => Kind)}
    (f : Rename X.layout m') (j : X.Inst) (x : RegisterSubset V m') {r' : Reg m'}
    (h : ¬ f.InImage r') :
    (fun t => t r') <$> (X.promote f).sem j x = (fun _ => x r') <$> X.sem j ((frame V f).get x) :=
  Hom.sem_of_not_image (promoteHom X f) j x h

end LayoutFrag

namespace LayoutCFrag

@[simp] theorem toCFrag_map_frame {X Y : LayoutCFrag Name M V} (f : X ⟶ Y) :
    (toCFrag.map f).frame = frame V f.rename := rfl

@[simp] theorem toCFrag_map_addr {X Y : LayoutCFrag Name M V} (f : X ⟶ Y) :
    (toCFrag.map f).addr = f.addr := rfl

/-- Forgetting the address, then the names, is forgetting the names, then the address. -/
theorem forget_toFrag :
    forget (Name := Name) (M := M) (V := V) ⋙ LayoutFrag.toFrag = toCFrag ⋙ CFrag.forget :=
  rfl

end LayoutCFrag

end Silmaril.Machine.RegisterLayout
