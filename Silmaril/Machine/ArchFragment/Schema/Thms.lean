module

public import Silmaril.Machine.ArchFragment.Schema.Defs
import Silmaril.Proofs.Machine.ArchFragment.Schema

/-!
# Laws of typed schemas

* `mem_layout`, `lookup_layout`, `kind_layout`, `mem_fp`, `mem_sub`, `lookup_sub`, `kind_sub`
  (in `Schema/Defs.lean`): every key is a schema register with its kind.
* `frame_comp_localEquiv`: typed storage framed through the published footprint frame is
  `RegisterFrame.subset` of the footprint on the typed file. With `isoFrame_symm_comp` this is
  the one coherence between typed keys and the `Finmap` schema.
* `frame_incl`: the frame of the renaming `incl p` (from the footprint as a layout of its own
  into the schema) is the footprint frame, both read as typed storage.
* `incl_liftM`: so promoting a step along `incl p` is framing it by the footprint.
* `viewAt_get`: an alias reads its lens on the typed value of its cell.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open RegisterLayout

/-- A frame through an equivalence, then back, is the identity. -/
theorem isoFrame_symm_comp {A B : Type} (e : A ≃ B) :
    (isoFrame e.symm).comp (isoFrame e) = RegisterFrame.id B :=
  Proofs.Machine.ArchFragment.isoFrame_symm_comp e

namespace Schema

variable (S : Schema)

/-- **Typed storage through a footprint frame** is the typed register-file subset. -/
theorem frame_comp_localEquiv (p : S.Key → Bool) :
    (Footprint.frame S.V (S.fp p)).comp (isoFrame (S.localEquiv p)) =
      (isoFrame S.fileEquiv).comp (RegisterFrame.subset S.Val fun k => p k = true) :=
  Proofs.Machine.ArchFragment.frame_comp_localEquiv S p

/-- **The footprint as a layout**: the frame of the renaming `incl p` is the footprint frame. -/
theorem frame_incl (p : S.Key → Bool) :
    (RegisterLayout.frame S.V (S.incl p)).comp (isoFrame (S.subEquiv p)) =
      (Footprint.frame S.V (S.fp p)).comp (isoFrame (S.localEquiv p)) :=
  Proofs.Machine.ArchFragment.frame_incl S p

/-- Promoting a step on the footprint's own layout along `incl p` is framing it by the
footprint. -/
theorem incl_liftM {M : Type → Type} [Functor M] [LawfulFunctor M] (p : S.Key → Bool)
    (f : S.Storage p → M (S.Storage p)) :
    (RegisterLayout.frame S.V (S.incl p)).liftM ((isoFrame (S.subEquiv p)).liftM f) =
      (Footprint.frame S.V (S.fp p)).liftM ((isoFrame (S.localEquiv p)).liftM f) := by
  rw [← RegisterFrame.comp_liftM, frame_incl, RegisterFrame.comp_liftM]

@[simp] theorem fileEquiv_apply (x : RegisterSubset S.V S.layout) (k : S.Key) :
    S.fileEquiv x k = cast (S.val_eq (S.reg k)) (x (S.reg k)) := rfl

theorem viewAt_get {W : Type} (k : S.Key) (v : RegisterFrame (S.Val k) W)
    (x : RegisterSubset S.V S.layout) : (S.viewAt k v).get x = v.get (S.fileEquiv x k) := rfl

end Schema

end Silmaril.Machine.ArchFragment
