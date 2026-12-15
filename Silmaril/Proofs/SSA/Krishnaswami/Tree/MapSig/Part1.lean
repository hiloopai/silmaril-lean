module

public import Silmaril.SSA.Krishnaswami.Tree.MapSig.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/MapSig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

variable {A A' : Type u} {R : A → Type u} {R' : A' → Type u} {X Y : Type u}

namespace Raw

variable (f : A → A') (g : ∀ a, R' (f a) ≃ R a)

theorem proof_mapSig_wf (t : Raw R X) : Wf (fun p => mapSig f g p t) := by
  intro p
  induction p generalizing t with
  | nil =>
    intro s hd
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [mapSig, e] at hd
    · cases z with
      | inl x => simp [mapSig, e] at hd
      | inr a =>
        by_cases h : s.1 = f a
        · simp [mapSig, e, h]
        · simp [mapSig, e, h] at hd
  | cons s₀ p ih =>
    intro s hd
    rcases Part.eq_none_or_eq_some (t []) with e | ⟨z, e⟩
    · simp [mapSig, e] at hd
    · cases z with
      | inl x => simp [mapSig, e] at hd
      | inr a =>
        by_cases h : s₀.1 = f a
        · simp only [List.cons_append, mapSig, e, Part.bind_some, Sum.elim_inr, h,
            dite_true] at hd ⊢
          exact ih _ s hd
        · simp [mapSig, e, h] at hd

theorem proof_mapSig_node (a : A) (κ : R a → Raw R X) (p : Path R') :
    mapSig f g p (node a κ) = node (f a) (fun r q => mapSig f g q (κ (g a r))) p := by
  cases p with
  | nil => simp [mapSig, node]
  | cons s p =>
    by_cases h : s.1 = f a
    · have hc : child (node a κ) ⟨a, g a (h ▸ s.2)⟩ = κ (g a (h ▸ s.2)) := by
        funext q; simp [child, node]
      simp [mapSig, node, h, hc]
    · simp [mapSig, node, h]

theorem proof_mapSig_cont (p : Path R') : ωScottContinuous fun t : Raw R X => mapSig f g p t := by
  induction p with
  | nil =>
    exact ContinuousHom.ωScottContinuous.bind (f := fun t : Raw R X => t [])
      (g := fun _ z => Part.some (Sum.map id f z)) (ωScottContinuous.apply [])
      ωScottContinuous.const
  | cons s p ih =>
    classical
    refine ContinuousHom.ωScottContinuous.bind (f := fun t : Raw R X => t [])
      (g := fun t z => Sum.elim (fun _ => Part.none) (fun a =>
        if h : s.1 = f a then mapSig f g p (child t ⟨a, g a (h ▸ s.2)⟩) else Part.none) z)
      (ωScottContinuous.apply []) ?_
    refine ωScottContinuous.of_apply₂ fun z => ?_
    cases z with
    | inl x => exact ωScottContinuous.const
    | inr a =>
      by_cases h : s.1 = f a
      · simp only [Sum.elim_inr, h, dite_true]
        exact ih.comp (ωScottContinuous.of_apply₂ fun q => ωScottContinuous.apply (_ :: q))
      · simp only [Sum.elim_inr, h, dite_false]
        exact ωScottContinuous.const

end Raw

end SSA
