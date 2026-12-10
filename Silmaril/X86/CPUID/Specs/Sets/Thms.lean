module

public import Silmaril.X86.CPUID.Specs.Sets.Defs

public section
namespace Silmaril.X86.CPUID.Specs

variable {A B : BundleSpec} {R S : ResultSpec} {V W : QuerySpec}

theorem project_lift_adjunction :
    (project B).implies R ↔ B.implies (lift R) :=
  ⟨fun h c hc q => h q (c q) ⟨c, hc, rfl⟩,
   fun h q _ ⟨c, hc, hw⟩ => hw ▸ h c hc q⟩

theorem project_mono (h : A.implies B) : (project A).implies (project B) :=
  fun _ _ ⟨c, hc, he⟩ => ⟨c, h c hc, he⟩

theorem lift_mono (h : R.implies S) : (lift R).implies (lift S) :=
  fun c hc q => h q (c q) (hc q)

theorem lift_project : B.implies (lift (project B)) :=
  project_lift_adjunction.mp (fun _ _ h => h)

theorem project_lift : (project (lift R)).implies R :=
  project_lift_adjunction.mpr (fun _ h => h)

theorem lift_inter : lift (R.inter S) = (lift R).inter (lift S) := by
  funext c
  exact propext ⟨fun h => ⟨fun q => (h q).1, fun q => (h q).2⟩,
    fun h q => ⟨h.1 q, h.2 q⟩⟩

/-- The converse need not hold. The two projections may use different bundles. -/
theorem project_inter : (project (A.inter B)).implies ((project A).inter (project B)) :=
  fun _ _ ⟨c, h, he⟩ => ⟨⟨c, h.1, he⟩, ⟨c, h.2, he⟩⟩

theorem possible_cylinder_adjunction :
    (∀ q, possible R q → V q) ↔ R.implies (cylinder V) :=
  ⟨fun h q w hw => h q ⟨w, hw⟩, fun h q ⟨w, hw⟩ => h q w hw⟩

theorem restrictVisibility_visible {q w} (h : V q) :
    restrictVisibility V R q w ↔ R q w := ⟨fun f => f h, fun r _ => r⟩

theorem restrictVisibility_hidden {q w} (h : ¬ V q) :
    restrictVisibility V R q w := fun v => (h v).elim

theorem restrictVisibility_mono (h : R.implies S) :
    (restrictVisibility V R).implies (restrictVisibility V S) :=
  fun q w r v => h q w (r v)

theorem restrictVisibility_inter :
    restrictVisibility V (R.inter S) =
      (restrictVisibility V R).inter (restrictVisibility V S) := by
  funext q w
  exact propext ⟨fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩,
    fun h v => ⟨h.1 v, h.2 v⟩⟩

theorem restrictVisibility_comp :
    restrictVisibility V (restrictVisibility W R) =
      restrictVisibility (fun q => V q ∧ W q) R := by
  funext q w
  exact propext ⟨fun h vw => h vw.1 vw.2, fun h v u => h ⟨v, u⟩⟩

theorem restrictVisibility_idem :
    restrictVisibility V (restrictVisibility V R) = restrictVisibility V R := by
  funext q w
  exact propext ⟨fun h v => h v v, fun h v _ => h v⟩

namespace BundleSpec

theorem forget_mono (h : A.implies B) : (forget V A).implies (forget V B) :=
  fun _ ⟨d, hd, he⟩ => ⟨d, h d hd, he⟩

theorem forget_inter :
    (forget V (A.inter B)).implies ((forget V A).inter (forget V B)) :=
  fun _ ⟨d, h, he⟩ => ⟨⟨d, h.1, he⟩, ⟨d, h.2, he⟩⟩

theorem forget_idem : forget V (forget V B) = forget V B := by
  funext c
  exact propext ⟨fun ⟨_, ⟨e, h, f⟩, g⟩ => ⟨e, h, fun q v => (g q v).trans (f q v)⟩,
    fun h => ⟨c, h, fun _ _ => rfl⟩⟩

end BundleSpec

theorem projected_spec_mono {α Context : Type} [LE α] [ProvidesSpec α Context]
    [MonotoneProvidesSpec α Context] {a b : α} (h : a ≤ b) (ctx : Context) :
    (project (ProvidesSpec.spec a ctx)).implies (project (ProvidesSpec.spec b ctx)) :=
  project_mono (MonotoneProvidesSpec.mono h ctx)

end Silmaril.X86.CPUID.Specs
