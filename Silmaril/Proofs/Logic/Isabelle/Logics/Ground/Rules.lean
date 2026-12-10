module

public import Silmaril.Logic.Isabelle.Logics.Ground.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Ground

open CategoryTheory Silmaril.Logic Silmaril.Logic.Isabelle Silmaril.Logic.Isabelle.Logics.Ground
open Institution Silmaril.Consequence HOLLight
open Institution.Metatheory (HolSig)

universe u

variable {J : Type} {S : HolSig} {D : DerivationSystem J} {a : J → Pure.Sentence S}

private theorem apply_rule {H : List Pure.Formula} {E : Set (Pure.Sentence S)} {ps : List J} {j : J}
    (d : Pure.Derives E [] H (clause a ps j).val)
    (hs : ∀ p ∈ ps, Pure.Derives E [] H (a p).val) : Pure.Derives E [] H (a j).val := by
  induction ps with
  | nil => exact d
  | cons p ps ih =>
    exact ih (.impE d (hs p (.head _))) (fun q hq => hs q (.tail _ hq))

private theorem discharge {E : Set (Pure.Sentence S)} {j : J} (ps : List J)
    (H : List Pure.Formula)
    (d : ∀ H', (∀ q ∈ H, q ∈ H') → (∀ p ∈ ps, (a p).val ∈ H') → Pure.Derives E [] H' (a j).val) :
    Pure.Derives E [] H (clause a ps j).val := by
  induction ps generalizing H with
  | nil => exact d H (fun _ h => h) (by simp)
  | cons p ps ih =>
    apply Pure.Derives.impI (a p).property
    refine ih _ fun H' hH hp => d H' (fun _ h => hH _ (.tail _ h)) ?_
    exact List.forall_mem_cons.mpr ⟨hH _ (.head _), hp⟩

theorem derive_clause {ps : List J} {j : J} (d : D.derives ps j) :
    (logic.{0} (rules D a)).Derives S ∅ (clause a ps j) := by
  apply discharge ps []
  intro H _ hp
  let sat (_ : Unit) p := Pure.Derives ((rules D a).obj S ∪ ∅) [] H (a p).val
  have step : D.LocallySound sat := fun _ r qs p hr hq =>
    apply_rule (.reuse (.extra (clause a qs p) (.inl ⟨le_rfl, r, qs, p, hr, rfl⟩))) hq
  exact DerivationSystem.derives_soundFor step _ _ d () (fun p h => .hyp (a p).property (hp p h))

theorem map_derives {Γ : Set J} {j : J} (h : (nativeER D).Derives Γ j) :
    (logic.{0} (rules D a)).Derives S (a '' Γ) (a j) := by
  obtain ⟨ps, hs, hd⟩ := h
  exact apply_rule ((logic.{0} (rules D a)).mono S (Set.empty_subset _) (derive_clause hd))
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

theorem instance_derives {r ps j} (h : D.Instance r ps j) : D.derives ps j := by
  obtain ⟨ts, ht, e⟩ := D.exists_trees (Γ := ps) (ps := ps) (fun _ hm => D.derives_closed.refl trivial hm)
  exact ⟨.infer r j ts, .infer (e.symm ▸ h) ht, rfl⟩

theorem realizes_models {M : Pure.Model.{u} S} {X : Syntactic.Theory (nativeER D)}
    (h : Realizes M a X.sentences) : Discrete.mk M ∈ (Pure.room S).modelsOf ((rules D a).obj S) := by
  rintro φ ⟨_, r, ps, j, hr, eq⟩ ρ ν π
  rw [eq, clause_iff]
  intro hp
  exact (h j ρ ν π).mpr (X.closed j
    ⟨ps, fun p hm => (h p ρ ν π).mp (hp p hm), instance_derives hr⟩)

end Silmaril.Proofs.Logic.Isabelle.Logics.Ground
