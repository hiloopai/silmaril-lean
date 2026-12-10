module

public import Silmaril.Logic.Institution.Grothendieck.Logic.Defs

@[expose] public section

/-! # Restriction and soundness of the total logic -/

namespace Silmaril.Logic.Institution.IndexedLogic

open CategoryTheory Metatheory

universe a b u v w m n x y

variable {Ind : Type a} [Category.{b} Ind] (L : IndexedLogic.{a, b, u, v, w, m, n} Ind)

/-- On a mixed arrow the two translations of proofs act in order. -/
theorem flat_map {X Y : IndexedCoInst.FlatSig L.institutions} (f : X ⟶ Y) :
    L.flat.entailmentSystem.map f =
      (L.map f.base).entailmentCoHom.app X.fiber ≫
        (L.component Y.base).entailmentSystem.map f.fiber := rfl

theorem sound_iff : L.flat.Sound ↔ ∀ i, (L.component i).Sound :=
  ⟨fun h i S => h ⟨i, S⟩, fun h X => h X.base X.fiber⟩

theorem complete_iff : L.flat.Complete ↔ ∀ i, (L.component i).Complete :=
  ⟨fun h i S => h ⟨i, S⟩, fun h X => h X.base X.fiber⟩

/-- Restriction recovers the entire room functor, including model arrows. -/
theorem restrict_rooms (i : Ind) : (L.ι i).Φ ⋙ L.flat.I = (L.component i).I :=
  Functor.ext (fun _ => rfl) fun _ _ f => ((L.ι i).ρ.naturality f).symm

theorem restrict_deduction (i : Ind) :
    (L.ι i).Φ ⋙ L.flat.entailmentSystem = (L.component i).entailmentSystem :=
  Functor.ext (fun _ => rfl) fun _ _ f => ((L.ι i).entailmentCoHom.naturality f).symm

theorem ι_conservative (i : Ind) : (L.ι i).Conservative :=
  fun S _ _ d => (L.component i).mono S (Set.image_id _).le d

variable {J : Type x} [Category.{y} J] (G : J ⥤ Ind)

theorem reindex_institutions : (L.reindex G).institutions = G ⋙ L.institutions := rfl

theorem pre_conservative : (L.pre G).Conservative :=
  fun X _ _ d => (L.reindex G).flat.mono X (Set.image_id _).le d

theorem pre_modelExpansive : (L.pre G).ModelExpansive :=
  fun _ M => ⟨M, rfl⟩

theorem reindex_piFamily : (L.reindex G).piFamily = G ⋙ L.piFamily := rfl

theorem pre_id : L.pre (𝟭 Ind) = LogicalSystem.CoHom.id L.flat := rfl

theorem pre_comp {K : Type*} [Category* K] (H : K ⥤ J) :
    L.pre (H ⋙ G) = ((L.reindex G).pre H).comp (L.pre G) := rfl

end Silmaril.Logic.Institution.IndexedLogic
