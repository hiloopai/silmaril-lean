module

public import Silmaril.Logic.Lem.Datatype.Source.Whole.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Whole.Assignments
public import Silmaril.Logic.Lem.Development.Targets.Equations.Thms

/-! # Retention of datatype meanings and a consistent primitive assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Whole
open Elaboration Development Standard.VerifiedTargets

variable {w v : World} {P : Adapter.Prepared}

/-- Read the preceding imports and each fresh table from one runtime.
The actual extension determines exactly which symbols survive. -/
def inputs (f : Extension w v) : Core.Interpretation (Imports f) :=
  (runtime v).reduct (includeImports f)

theorem inputs_restore (f : Extension w v) (C : Development.Contract w.frag)
    (admit : runtime w ∈ C.admitted) :
    Target.permitted pinned f C (inputs f) ∧ restore f (inputs f) = runtime v := by
  have h := (runtime_admitted f C).mpr admit
  have eq := restore_reduct f h
  exact ⟨(Target.permitted_iff _ _ _ _).mpr (eq.symm ▸ h), eq⟩

/-- With a real primitive installation, pinning also rules out any
other assignment. If the start excludes its runtime there is none. -/
theorem pinned_iff (f : Extension w v) (actual : installs f = true)
    (C : Development.Contract w.frag) (I : Core.Interpretation (Imports f)) :
    Target.permitted pinned f C I ↔ runtime w ∈ C.admitted ∧ I = inputs f := by
  rw [Target.permitted_iff, installed_models f C actual]
  exact ⟨fun ⟨h, e⟩ => ⟨h, (restore_free f I).2.symm.trans (congrArg (·.reduct (includeImports f)) e)⟩,
    fun ⟨h, e⟩ => ⟨h, e.symm ▸ (inputs_restore f C h).2⟩⟩

/-- The same assigned group witnesses the constructor equations and
the existence of a unique compatible table on the restored carriers.
Use the whole history ending at `z`, including earlier imports. -/
theorem supply {f : Extension w v} {s l ds pub z} (tail : Extension v z)
    {x : Reconstruction.Whole.Installation (Reconstruction.Whole.Datatypes.contract P) f s ⟨l, .types ds⟩ pub}
    (ok : Reconstruction.Whole.Datatypes.law P x)
    {u} (history : Extension u z) (actual : installs history = true) (C : Development.Contract u.frag)
    (I : Core.Interpretation (Imports history)) (permitted : Target.permitted pinned history C I) :
    ∃ a : Adapter.Assigned P s ds, pub = a.pub ∧ a.Meaning z.frame ∧
      Consistent a (restore history I) := by
  obtain ⟨a, eq, h⟩ := after (x := x) tail ok
  rw [((installed_models _ C actual _).mp ((Target.permitted_iff _ _ _ _).mp permitted)).2]
  exact ⟨a, eq, h, consistent z a h⟩

end Silmaril.Logic.Lem.Datatype.Source.Whole
