module

public import Silmaril.SSA.HeapAccessible.Algebras.Defs

public section

namespace Silmaril.SSA.HeapAccessible.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
open HeapLocal HeapLocal.Algebra
variable (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool)

theorem forgetFinitary : (Algebra.forget A H b).IsFinitelyAccessible.{0} := by
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ?_⟩
  have := hasColimits A H
  let := createsFiltered A H b J
  infer_instance

theorem freeProbe_presentable (s : Shape A H) : IsFinitelyPresentable.{0} (Free b (probe s)) := by
  have := Cardinal.fact_isRegular_aleph0.{0}
  have := forgetFinitary A H b
  have := probe_presentable s
  exact (adjunction A H b).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0 (probe s)

theorem freeProbes_separate : (freeProbes A H b).IsSeparating := by
  intro X Y f g h
  apply Algebra.hom_ext
  apply probes_separate A H
  rintro _ ⟨s⟩ k
  have e := h _ ⟨s⟩ (fold (X := X) k)
  have e' := congrArg (fun v => ((adjunction A H b).homEquiv (probe s) Y) v) e
  simp only [Adjunction.homEquiv_naturality_right, fold, Equiv.apply_symm_apply] at e'
  exact e'

theorem algebraGenerator : (freeProbes A H b).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨freeProbes_separate A H b, fun X Y i hi h => ?_⟩
  let G := Algebra.forget A H b
  have : IsIso (G.map i) := (strongGenerator A H).isIso_of_mono (G.map i) (by
    rintro _ ⟨s⟩ k
    obtain ⟨f, hf⟩ := h _ ⟨s⟩ (fold (X := Y) k)
    refine ⟨((adjunction A H b).homEquiv _ X) f, ?_⟩
    dsimp only [G] at hf ⊢
    erw [← Adjunction.homEquiv_naturality_right, hf, fold, Equiv.apply_symm_apply])
  exact isIso_of_reflects_iso i G

theorem locallyFinitelyPresentableAlgebras : IsLocallyFinitelyPresentable.{0} (Alg A H b) := by
  have := hasAlgebraColimits A H b
  have := Cardinal.fact_isRegular_aleph0.{0}
  apply (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (Alg A H b) Cardinal.aleph0).mpr
  exact ⟨freeProbes A H b, inferInstance, algebraGenerator A H b, fun _ ⟨s⟩ => freeProbe_presentable A H b s⟩

end Silmaril.SSA.HeapAccessible.Proofs
