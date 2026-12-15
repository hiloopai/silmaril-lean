module

public import Silmaril.SSA.Krishnaswami.Dom.ContMonad.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/ContMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

namespace ContMonad

variable (M : ContMonad.{u}) {Δ Δ' A A' B C : Type u}

theorem proof_iterF_cont (g : Δ × A → M.T (B ⊕ A)) : ωScottContinuous (M.iterF g) := by
  refine ωScottContinuous.of_apply₂ fun p => ?_
  refine (M.bind_cont_right (g p)).comp (ωScottContinuous.of_apply₂ fun z => ?_)
  cases z with
  | inl b => exact ωScottContinuous.const
  | inr a => exact ωScottContinuous.apply (p.1, a)

theorem proof_iter_apply (g : Δ × A → M.T (B ⊕ A)) (p : Δ × A) :
    M.iter g p = M.bind (g p) (Sum.elim M.ret fun a => M.iter g (p.1, a)) :=
  (congrFun (lfp_fix (M.proof_iterF_cont g)) p).symm

theorem proof_iter_reidx (u : Δ' → Δ) (g : Δ × A → M.T (B ⊕ A)) :
    (fun p : Δ' × A => M.iter g (u p.1, p.2)) = M.iter fun p => g (u p.1, p.2) :=
  lfp_fusion (u := fun (φ : Δ × A → M.T B) (p : Δ' × A) => φ (u p.1, p.2))
    (M.proof_iterF_cont g) (M.proof_iterF_cont _)
    (ωScottContinuous.of_apply₂ fun p => ωScottContinuous.apply (u p.1, p.2))
    rfl fun _ => rfl

theorem proof_iter_bind (g : Δ × A → M.T (B ⊕ A)) (h : Δ × B → M.T C) :
    M.bindK (M.iter g) (fun p => h (p.1.1, p.2)) =
      M.iter (M.bindK g (M.case (M.bindK (fun p => h (p.1.1, p.2)) (M.pure fun p => Sum.inl p.2))
        (M.pure fun p => Sum.inr p.2))) := by
  refine lfp_fusion (u := fun (φ : Δ × A → M.T B) => M.bindK φ fun p => h (p.1.1, p.2))
    (M.proof_iterF_cont g) (M.proof_iterF_cont _) ?_ ?_ ?_
  · refine ωScottContinuous.of_apply₂ fun p => ?_
    exact (M.bind_cont_left _).comp (ωScottContinuous.apply p)
  · funext p
    exact M.bot_bind _
  · intro φ
    funext ⟨d, a⟩
    simp only [bindK, iterF, M.bind_assoc]
    congr 1
    funext z
    cases z with
    | inl b => simp [case, pure, bindK, M.ret_bind, M.bind_assoc, M.bind_ret]
    | inr a' => simp [case, pure, M.ret_bind]

theorem proof_iter_codiag (g : Δ × A → M.T ((B ⊕ A) ⊕ A)) :
    M.iter (M.iter g) = M.iter (M.bindK g (M.pure fun p => codiag p.2)) := by
  -- one unfolding of the loop on the right, in terms of `g`
  have unfold : ∀ (φ : Δ × A → M.T B) (p : Δ × A),
      M.iterF (M.bindK g (M.pure fun p => codiag p.2)) φ p =
        M.bind (g p) (Sum.elim (Sum.elim M.ret fun a => φ (p.1, a)) fun a => φ (p.1, a)) := by
    intro φ p
    simp only [iterF, bindK, pure, M.bind_assoc, M.ret_bind]
    congr 1
    funext z
    rcases z with (b | a) | a <;> rfl
  -- composing one unfolding of the inner loop with the rest of the outer loop
  have inner : ∀ (ψ : Δ × A → M.T (B ⊕ A)) (φ : Δ × A → M.T B) (p : Δ × A),
      M.bind (M.iterF g ψ p) (Sum.elim M.ret fun a => φ (p.1, a)) =
        M.bind (g p) (Sum.elim (Sum.elim M.ret fun a => φ (p.1, a))
          fun a => M.bind (ψ (p.1, a)) (Sum.elim M.ret fun a => φ (p.1, a))) := by
    intro ψ φ p
    simp only [iterF, M.bind_assoc]
    congr 1
    funext z
    rcases z with (b | a) | a <;> simp [M.ret_bind]
  apply le_antisymm
  · -- the least fixed point on the right is a prefixed point of the outer loop
    apply lfp_le (M.proof_iterF_cont _).monotone
    set m := M.iter (M.bindK g (M.pure fun p => codiag p.2)) with hm
    have hfix : ∀ p, m p = M.bind (g p)
        (Sum.elim (Sum.elim M.ret fun a => m (p.1, a)) fun a => m (p.1, a)) := fun p => by
      rw [← unfold m p]
      exact (congrFun (lfp_fix (M.proof_iterF_cont _)) p).symm
    refine lfp_induct (F := M.iterF g) (M.proof_iterF_cont g).monotone
      (u := fun (ψ : Δ × A → M.T (B ⊕ A)) (p : Δ × A) =>
        M.bind (ψ p) (Sum.elim M.ret fun a => m (p.1, a))) ?_ ?_ ?_
    · refine ωScottContinuous.of_apply₂ fun p => ?_
      exact (M.bind_cont_left _).comp (ωScottContinuous.apply p)
    · intro p
      change M.bind ⊥ _ ≤ _
      rw [M.bot_bind]
      exact bot_le
    · intro ψ ih p
      change M.bind (M.iterF g ψ p) _ ≤ m p
      rw [inner, hfix p]
      apply M.bind_mono_right
      intro z
      rcases z with (b | a) | a
      · exact le_rfl
      · exact le_rfl
      · exact ih (p.1, a)
  · -- the double loop is a fixed point of the loop on the right
    apply lfp_le (M.proof_iterF_cont _).monotone
    apply le_of_eq
    funext p
    rw [unfold]
    conv_rhs => rw [M.proof_iter_apply (M.iter g) p, M.proof_iter_apply g p]
    rw [M.bind_assoc]
    congr 1
    funext z
    rcases z with (b | a) | a
    · simp [M.ret_bind]
    · simp [M.ret_bind]
    · simp only [Sum.elim_inr]
      exact M.proof_iter_apply (M.iter g) (p.1, a)

theorem proof_iter_unif (h : Δ × A → A') (g : Δ × A → M.T (B ⊕ A)) (g' : Δ × A' → M.T (B ⊕ A'))
    (hyp : M.bindK g (M.case (M.pure fun p => Sum.inl p.2)
        (M.pure fun p => Sum.inr (h (p.1.1, p.2)))) = fun p => g' (p.1, h p)) :
    M.iter g = fun p => M.iter g' (p.1, h p) := by
  symm
  refine lfp_fusion (u := fun (φ : Δ × A' → M.T B) (p : Δ × A) => φ (p.1, h p))
    (M.proof_iterF_cont g') (M.proof_iterF_cont g)
    (ωScottContinuous.of_apply₂ fun p => ωScottContinuous.apply (p.1, h p)) rfl ?_
  intro φ
  funext ⟨d, a⟩
  have e := congrFun hyp (d, a)
  change M.bind (g' (d, h (d, a))) _ = M.bind (g (d, a)) _
  rw [← e]
  simp only [bindK, M.bind_assoc]
  congr 1
  funext z
  cases z <;> simp [case, pure, M.ret_bind]

end ContMonad

end SSA
