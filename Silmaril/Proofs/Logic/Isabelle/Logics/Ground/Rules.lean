module

public import Silmaril.Logic.Isabelle.Logics.Ground.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Ground

open CategoryTheory Silmaril.Logic Silmaril.Logic.Isabelle Silmaril.Logic.Isabelle.Logics.Ground
open Institution Silmaril.Consequence HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {J : Type} {S : HolSig} {D : DerivationSystem J} {a : J → Pure.Sentence S}

private theorem apply_rule {E : Set (Pure.Sentence S)} {ps : List J} {j : J}
    (d : Pure.Derives E [] [] (clause a ps j).val)
    (hs : ∀ p ∈ ps, Pure.Derives E [] [] (a p).val) : Pure.Derives E [] [] (a j).val := by
  induction ps with
  | nil => exact d
  | cons p ps ih =>
    exact ih (.impE d (hs p (.head _))) (fun q hq => hs q (.tail _ hq))

theorem map_derives {Γ : Set J} {j : J} (h : (nativeER D).Derives Γ j) :
    (logic.{0} (rules D a)).Derives S (a '' Γ) (a j) := by
  obtain ⟨ps, hs, hd⟩ := h
  have step : D.LocallySound (fun (X : Set J) p =>
      (logic.{0} (rules D a)).Derives S (a '' X) (a p)) := by
    intro X r qs p hr hq
    apply apply_rule (a := a) (ps := qs) _ hq
    exact .extra _ (.inl ⟨le_rfl, r, qs, p, hr, rfl⟩)
  exact DerivationSystem.derives_soundFor step _ _ hd Γ
    (fun p hp => .extra (a p) (.inr ⟨p, hs p hp, rfl⟩))

private theorem clause_iff (M : Pure.Model.{u} S) (ρ : TypeValuation) (ν : FreeEnv M.object ρ)
    (π : Nat → Prop) (ps : List J) (j : J) :
    Pure.Holds M ρ ν π BoundEnv.empty (clause a ps j).val ↔
      ((∀ p ∈ ps, Pure.Holds M ρ ν π BoundEnv.empty (a p).val) →
        Pure.Holds M ρ ν π BoundEnv.empty (a j).val) := by
  induction ps with
  | nil => simp [clause]
  | cons p ps ih =>
    simp only [clause, Pure.Holds, ih, List.forall_mem_cons, and_imp]

theorem realizes_models {M : Pure.Model.{u} S} {X : Syntactic.Theory (nativeER D)}
    (h : Realizes M a X.sentences) : Discrete.mk M ∈ (Pure.room S).modelsOf ((rules D a).obj S) := by
  rintro φ ⟨_, r, ps, j, hr, eq⟩ ρ ν π
  rw [eq, clause_iff]
  intro hp
  refine (h j ρ ν π).mpr (X.closed j ⟨ps, fun p hm => (h p ρ ν π).mp (hp p hm), ?_⟩)
  obtain ⟨ts, ht, e⟩ := D.exists_trees (Γ := ps) (ps := ps) (fun _ hm => D.derives_closed.refl trivial hm)
  exact ⟨.infer r j ts, .infer (e.symm ▸ hr) ht, rfl⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.Ground
