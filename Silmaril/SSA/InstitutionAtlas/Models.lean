module

public import Silmaril.SSA.CalculusInstitution.Fragments
public import Silmaril.SSA.CalculusInstitution.Monadic
public import Silmaril.SSA.StrongIndexed.Thms

/-!
# From monadic consequence to enriched consequence

Use the two monads induced by Neel Krishnaswami's EEC† models. They
are allowed to differ. No assumption about reconstructing arbitrary
Freyd categories or expanding arbitrary monads is needed.
-/

public section

namespace Silmaril.SSA.InstitutionAtlas.Models

open _root_.SSA CalculusInstitution Logic.Institution CategoryTheory

universe v u d

variable {S : Sig} {L : Language.{1,0,0} Sig} (F : Freyd.Fragment.{v,v,u,d} L)

private theorem over_world (W : World.{v,v,u}) (T : MonadWorld.{v,u}) (h : T.world = W)
    (I : Interp S W.K) :
    ∃ N, (F.kleisli.ρ.app S).mod.obj N = ⟨⟨W, I⟩⟩ := by
  subst W
  exact ⟨⟨⟨T, I⟩⟩, rfl⟩

variable {ε : Eff} (M : (Enriched.allCmp.{v,u}.room S).Mod)

theorem direct_reduct :
    ∃ N, ((Freyd.iter ε).kleisli.ρ.app S).mod.obj N = ((Enriched.embedDirect ε).ρ.app S).mod.obj M :=
  over_world _ M.as.1.direct ⟨M.as.1.V, StrongIndexed.directElgot M.as.1.M⟩
    (congrArg (World.mk M.as.1.V) (StrongIndexed.directElgot_eq M.as.1.M)) M.as.2.toD

theorem label_reduct :
    ∃ N, (Freyd.lab.kleisli.ρ.app S).mod.obj N = (Enriched.embedLabel.ρ.app S).mod.obj M :=
  over_world _ M.as.1.label ⟨M.as.1.V, StrongIndexed.labelElgot M.as.1.M⟩
    (congrArg (World.mk M.as.1.V) (StrongIndexed.labelElgot_eq M.as.1.M)) M.as.2.toL

private theorem transfer (c : F.categorical.room S ⟶ Enriched.allCmp.{v,u}.room S)
    (lift : ∀ M, ∃ N, (F.kleisli.ρ.app S).mod.obj N = c.mod.obj M)
    {Γ : Set (Sentence L S)} {p : Sentence L S} (h : (F.monadic.room S).Entails Γ p) :
    (Enriched.allCmp.room S).Entails (c.sen '' Γ) (c.sen p) := fun M hm => by
  obtain ⟨N, e⟩ := lift M
  have test (x) : (Enriched.allCmp.room S).Sat M (c.sen x) ↔ (F.monadic.room S).Sat N x :=
    (c.sat M x).trans (by rw [← e]; rfl)
  exact (test p).mpr (h N (fun x hx => (test x).mp (hm _ ⟨x, hx, rfl⟩)))

/-- Testing all strong Elgot monads suffices for embedded λ_iter
equations, even with premises over different local vocabularies. -/
theorem direct_consequence {Γ : Set (Sentence (direct ε) S)} {p : Sentence (direct ε) S}
    (h : ((Freyd.iter.{v,v,u} ε).monadic.room S).Entails Γ p) :
    (Enriched.allCmp.{v,u}.room S).Entails (((Enriched.embedDirect ε).ρ.app S).sen '' Γ)
      (((Enriched.embedDirect ε).ρ.app S).sen p) :=
  transfer _ _ direct_reduct h

/-- The same test for both forms of λ_lab judgment, using the label monad. -/
theorem label_consequence {Γ : Set (Sentence labels S)} {p : Sentence labels S}
    (h : (Freyd.lab.{v,v,u}.monadic.room S).Entails Γ p) :
    (Enriched.allCmp.{v,u}.room S).Entails ((Enriched.embedLabel.ρ.app S).sen '' Γ)
      ((Enriched.embedLabel.ρ.app S).sen p) :=
  transfer _ _ label_reduct h

end Silmaril.SSA.InstitutionAtlas.Models
