module

public import Silmaril.Logic.Isabelle.Derivation.Lattice.Thms

@[expose] public section

/-! # Institution comorphisms for same-syntax derivability inclusions -/

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory Institution Isabelle.Pure
open Institution.Metatheory (HolSig LogicalSystem)

universe u
variable {A B C : Axioms}

/-- A model of the target validates the source axioms by Pure soundness. -/
theorem Included.models (h : Included A B) (S : HolSig) :
    (Pure.room.{u} S).modelsOf (B.obj S) ⊆ (Pure.room.{u} S).modelsOf (A.obj S) :=
  fun M hM φ ha => logic_sound B S ∅ φ (h.global S ∅ φ (.extra φ (.inl ha)))
    (AxiomFamily.model Pure.inst.{u} B S M hM) (fun _ hx => hx.elim)

/-- Lift the identity on signatures to the existing category of semantically closed theories. -/
def Included.theoryMap (h : Included A B) :
    AxiomFamily.presentation Pure.inst.{u} A ⋙ Theory.ofPresentation Pure.inst ⟶
      AxiomFamily.presentation Pure.inst.{u} B ⋙ Theory.ofPresentation Pure.inst where
  app S := Theory.homMk (𝟙 S) fun _ hd M hM => hd M (h.models S hM)
  naturality _ _ σ := Theory.hom_ext ((Category.comp_id σ).trans (Category.id_comp σ).symm)

/-- Derivability and satisfaction travel together on this subcategory. -/
def Included.coHom (h : Included A B) : LogicalSystem.CoHom (logic.{u} A) (logic.{u} B) where
  Φ := 𝟭 _
  ρ := Functor.whiskerRight h.theoryMap (Theory.institution Pure.inst)
  map_derives S P φ d := (logic B).mono S (fun ψ hp => ⟨ψ, hp, rfl⟩) (h.global S P φ d)

@[simp] theorem Included.sen (h : Included A B) (S : HolSig) :
    (h.coHom.{u}.ρ.app S).sen = id := rfl

theorem Included.satisfaction (h : Included A B) (S : HolSig)
    (M : ((rooms.{u} B).obj S).Mod) (φ : Sentence S) :
    ((rooms B).obj S).Sat M φ ↔ ((rooms A).obj S).Sat ((h.coHom.ρ.app S).mod.obj M) φ :=
  (h.coHom.ρ.app S).sat M φ

theorem Included.restrict_forget (h : Included A B) (S : HolSig) :
    (h.coHom.{u}.ρ.app S).mod ⋙ AxiomFamily.forget Pure.inst.{u} S A =
      AxiomFamily.forget Pure.inst.{u} S B := by
  change AxiomFamily.forget Pure.inst.{u} S B ⋙ (Pure.inst.{u}.map (𝟙 S)).mod = _
  rw [Pure.inst.map_id]
  rfl

theorem coHom_of_le (h : A ≤ B) : (included_of_le h).coHom.{u} = inclusion h := rfl

/-- Extend the Isabelle institution functor to the thin derivability category. -/
def deductiveFamily : Deductive ⥤ CoIns.{0, 0, 0, u + 1, u + 1} where
  obj D := family.obj D.axioms
  map f := (Included.coHom f.le).toInstCoHom
  map_id D := family.map_id D.axioms
  map_comp f g := Inst.CoHom.ext rfl (NatTrans.ext (funext fun S =>
    (Theory.institution Pure.inst).map_comp ((Included.theoryMap f.le).app S)
      ((Included.theoryMap g.le).app S)))

theorem deductiveFamily_extends : toDeductive ⋙ deductiveFamily.{u} = family := rfl

end Silmaril.Logic.Isabelle.Derivation
