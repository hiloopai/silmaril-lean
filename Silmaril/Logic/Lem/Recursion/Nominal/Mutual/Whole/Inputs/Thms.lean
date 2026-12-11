module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Models

/-! # Existence and uniqueness at the actual primitive inputs -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs
open Core Elaboration Standard.Denotation.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v} (g : Group P t f s d p)

/-- The original operands determine the whole curried table at the preceding model. -/
theorem equations_iff (M : @Model w.types w.frag) (law : g.source.Laws M)
    (B : @Model w.types g.layout.family.fragment) :
    Equations g M B ↔ B = assign (fun δ => (g.layout.code g.terms).run δ M g.realization) :=
  Proofs.equations_iff g M law B

/-- The fresh public symbols must implement the fold recomputed at the old reduct. -/
theorem solves_iff (N : @Model w.types v.frag)
    (law : g.source.Laws (@Model.reduct w.types _ _ f.hom N)) :
    letI := w.types
    Solves g ⟨_, N⟩ ↔ N.reduct g.hom = assign (fun δ => (g.layout.code g.terms).run δ (N.reduct f.hom) g.realization) :=
  Proofs.solves_iff g N law

theorem runtime_solves : Solves g (Development.runtime v) :=
  Proofs.runtime_solves g

/-- At least one group matches the exact trees. Every such group has the public solution. -/
theorem meaning_iff (i : Reconstruction.Whole.Installation (contract P t) f s d p) (N : Interpretation v.frag) :
    meaning P t i N ↔ (∃ g : Group P t f s d p, i = g.installation) ∧
      ∀ g : Group P t f s d p, i = g.installation → Solves g N :=
  Proofs.meaning_iff i N

variable {policy : Development.InstallPolicy} {C : Development.Contract w.frag}

/-- Fixing the fresh references leaves the preceding model free.
The independent equations hold exactly when this variation preserves
the recursive functions. Specialize `ref` with `fresh_at`. -/
theorem reference_iff (N : @Model w.types v.frag)
    (ref : ∀ i, ReferenceAt policy (g.layout.family.key s i))
    (absent : ∀ i, v.bodyAt (g.layout.family.key s i) = none)
    (h : Interpretation.mk w.types N ∈ (Development.follow policy f C).admitted)
    (law : g.source.Laws (@Model.reduct w.types _ _ f.hom N)) :
    letI := w.types
    Solves g ⟨_, N⟩ ↔ ∀ δ, (g.layout.code g.terms).run δ (N.reduct f.hom) g.realization = g.published δ :=
  Proofs.reference_iff g N ref absent h law

/-- An installation with at least one pinned batch needs only a
matching source certificate. Conversely the input law entails matching. -/
theorem pinned_iff (i : Reconstruction.Whole.Installation (contract P t) f s d p)
    (batch : Development.installs f) :
    inputLaw Development.pinned (meaning P t) i ↔ Matches P t i := by
  rw [pinned_input_iff i batch]
  exact ⟨And.left, fun h => ⟨h, fun g _ => runtime_solves g⟩⟩

/-- Type allocations and nominal recursive equations cannot
authorize the same declaration, even with different plans. -/
theorem disjoint {q e} (alloc : Reconstruction.Whole.Datatypes.contract P f s d p q) :
    ¬ contract P t f s d p e := by
  rintro ⟨g, _⟩
  obtain ⟨_, same, _⟩ := g.layout.site
  cases alloc.choose_spec.1.symm.trans same

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs
