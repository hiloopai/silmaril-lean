module

public import Silmaril.Calculi.MLIRSSA.Ordered.Institution.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Institution.Reduct

/-! # Satisfaction across ordered MLIR, λ_iter and λ_lab -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Institution

open CategoryTheory Silmaril.SSA.CalculusInstitution Silmaril.Logic.Institution

variable {V : Type} {S T : Signature V}

theorem interpretation_reduct (f : S ⟶ T) (M : Model T.op) :
    interpretation (reduct f M) = Freyd.restrict (sigMap f) (interpretation M) :=
  Proofs.interpretation_reduct f M

theorem standard_reduct (f : S ⟶ T) (M : Model T.op) :
    (native.reduct (sigMap f)).obj (standard M) = standard (reduct f M) :=
  congrArg (fun I => (⟨⟨(), I⟩⟩ : (native.room (sig S.op)).Mod)) (interpretation_reduct f M).symm

/-- The expansion acts on actual model objects and is natural for
port-preserving dialect maps, including noninjective ones. -/
def expansion (V : Type) : models V ⟶ (signatures V).op ⋙ Freyd.interpretations world where
  app _ := ↾fun M => ⟨(), interpretation M⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro M
    exact congrArg (Sigma.mk ()) (interpretation_reduct f.unop M)

theorem linked_map (f : S ⟶ T) (p : Sentence (blocks V) S) :
    linked (p.map f) = (linked p).map (sigMap f) :=
  congrArg (fun l => Sentence.mk _ l (nativeEquation p.source p.equation))
    ((signatures V).map_comp p.link f)

/-- Reuse the existing institution of typed computations. The ambient
signature can import the two programs from a smaller dialect. -/
theorem linked_satisfaction (M : Model S.op) (p : Sentence (blocks V) S) :
    (native.room (sig S.op)).Sat (standard M) (linked p) ↔
      ((source V).room S).Sat ⟨M⟩ p := by
  change native.Holds ((native.reduct (sigMap p.link)).obj (standard M)) _ ↔ _
  rw [standard_reduct]
  exact relational_satisfaction (reduct p.link M) p.equation.lhs p.equation.rhs

/-- Dispatch to a single continuation with the complete tagged value. -/
theorem label_satisfaction (M : Model S.op) (p : Sentence (blocks V) S) :
    ((Freyd.lab.inFamily world).room (sig S.op)).Sat (standard M) ((linked p).translate toLabel) ↔
      ((source V).room S).Sat ⟨M⟩ p :=
  (Freyd.holds_C world .pure _ _ (linked p).equation).trans (linked_satisfaction M p)

/-- Both institutions use standard ordered models with their discrete
arrows. The target permits arbitrary pure programs over the generated sorts. -/
def validation (V : Type) : Inst.CoHom (source V).inst (target V).inst :=
  Semantics.comorphism _ _ translate (𝟙 _) (fun _ M e => relational_satisfaction M.as e.lhs e.rhs)

/-- Consequence for arbitrary assumptions in the standard models. -/
theorem entails_iff (Γ : Set (Sentence (blocks V) S)) (p : Sentence (blocks V) S) :
    ((source V).room S).Entails Γ p ↔
      ((target V).room S).Entails (Sentence.translate translate '' Γ) (p.translate translate) :=
  Corridor.entails_map_iff ((validation V).ρ.app S) (fun M => ⟨M, rfl⟩) Γ p

end Silmaril.MLIRSSA.Ordered.Institution
