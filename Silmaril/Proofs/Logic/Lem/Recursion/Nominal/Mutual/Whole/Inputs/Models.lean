module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Primitive

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Proofs
open Core Elaboration Standard.Denotation.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v} (g : Group P t f s d p)

theorem equations_iff (M : @Model w.types w.frag) (law : g.source.Laws M)
    (B : @Model w.types g.layout.family.fragment) :
    Equations g M B ↔ B = assign (fun δ => (g.layout.code g.terms).run δ M g.realization) :=
  Whole.Proofs.assignment _ (fun _ => forall_congr' fun δ =>
    (satisfies_iff ..).trans (g.source.equationsAt law g.realization δ _)) B

theorem solves_iff (N : @Model w.types v.frag)
    (law : g.source.Laws (@Model.reduct w.types _ _ f.hom N)) :
    letI := w.types
    Solves g ⟨_, N⟩ ↔ N.reduct g.hom = assign (fun δ => (g.layout.code g.terms).run δ (N.reduct f.hom) g.realization) := by
  let _ := w.types
  have eq := equations_iff g _ law
  constructor
  · rintro ⟨M, h, solution⟩
    cases h
    exact (eq _).mp ((solution _).mpr rfl)
  · intro h
    exact ⟨N, rfl, fun B => (eq B).trans (iff_of_eq (congrArg (B = ·) h.symm))⟩

private theorem runtimeAt {D : TypeModel} (e : v.types = D) :
    Development.runtime v = ⟨D, v.runtimeAt e⟩ := by cases e; rfl

theorem runtime_solves : Solves g (Development.runtime v) := by
  refine ⟨v.runtimeAt f.types_eq, runtimeAt _, fun B => ?_⟩
  unfold Equations
  rw [f.runtime_reduct]
  have eq := g.assignment_iff B
  unfold Group.Assigns Group.Equations at eq
  rw [f.runtime_reduct] at eq
  exact eq

theorem meaning_iff (i : Reconstruction.Whole.Installation (contract P t) f s d p) (N : Interpretation v.frag) :
    meaning P t i N ↔ (∃ g : Group P t f s d p, i = g.installation) ∧
      ∀ g : Group P t f s d p, i = g.installation → Solves g N := by
  unfold meaning
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨g, same, eq⟩
    cases i
    cases same
    cases eq_of_heq eq
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact g.matches

variable {policy : Development.InstallPolicy} {C : Development.Contract w.frag}

private theorem runtime_value {D : TypeModel} (e : v.types = D) {σ} (a : v.frag.Const σ) :
    HEq (v.runtime σ a) (v.runtimeAt e σ a) := by cases e; rfl

theorem reference (N : @Model w.types v.frag)
    (ref : ∀ i, ReferenceAt policy (g.layout.family.key s i))
    (absent : ∀ i, v.bodyAt (g.layout.family.key s i) = none)
    (h : Interpretation.mk w.types N ∈ (Development.follow policy f C).admitted) :
    @Model.reduct w.types _ _ g.hom N = g.designated := by
  funext σ a
  obtain ⟨i, rfl⟩ := a
  have hit := opaque_value (ref i) f C (g.fresh i).1 (g.exports.found i) (absent i) _ h
  exact eq_of_heq (hit.2.trans (runtime_value f.types_eq (g.exports.symbol i)))

theorem reference_iff (N : @Model w.types v.frag)
    (ref : ∀ i, ReferenceAt policy (g.layout.family.key s i))
    (absent : ∀ i, v.bodyAt (g.layout.family.key s i) = none)
    (h : Interpretation.mk w.types N ∈ (Development.follow policy f C).admitted)
    (law : g.source.Laws (@Model.reduct w.types _ _ f.hom N)) :
    letI := w.types
    Solves g ⟨_, N⟩ ↔ ∀ δ, (g.layout.code g.terms).run δ (N.reduct f.hom) g.realization = g.published δ := by
  let _ := w.types
  erw [solves_iff g N law, reference g N ref absent h, g.designated_eq]
  constructor
  · intro eq δ
    have same := congrArg (fun B => table δ B (slotSymbol g.layout.family)) eq.symm
    erw [table_assign, table_assign] at same
    exact same
  · intro eq
    exact congrArg assign (funext eq).symm

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Proofs
