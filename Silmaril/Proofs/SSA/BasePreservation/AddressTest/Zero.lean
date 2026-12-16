module

public import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Domain

/-! Rebuild replacement at the restricted input and then restore the
statement, whose exhale still mentions the unrestricted input. -/

public section

namespace SSA.BasePreservation.AddressTest.Proofs

open Ref Nom SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {σ : Subst Γ Δ} {U : Assn (model N) Δ}

theorem within_zero_iff (he : U.Entails .emp) :
    Within 0 σ U ↔ ∀ δ, emp ∈ U.sat δ → supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) := by
  simp only [Within, he, true_and, extra, Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

private theorem exit {Q : Assn (model N) (A :: Addr :: Γ)} (hg : Within 0 σ U) :
    (((freshExit Q).substS σ.lift).star U.wk).Entails (freshExit (Q.substS σ.lift.lift)) := by
  rintro ⟨δ, x⟩ w hw
  obtain ⟨hq, hu⟩ := (mem (lift hg).1 _ _ _).mp hw
  change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, x)) at hq
  rw [Model.substEnv_lift] at hq
  exact freshExit_move σ δ x w (fun _ h => (within_zero_iff hg.1).mp hg δ hu (Finset.mem_inter.mp h).2) hq

private theorem cut {P T F : Assn (model N) Δ} {Q : Assn (model N) (A :: Addr :: Δ)}
    {l : sig.LTy} {L : LTyR (model N) Δ l} {r : RTm (model N) (A :: Δ) l .reg} {ε : Fx}
    (he : HeapTypicality.Exact P) (ht : T.Entails P)
    (d : Proven (.reg .part L (statement P Q r) (T.star F) ε)) :
    Proven (.reg .part L (statement T Q r) (T.star F) ε) ∧
      Proven (.eqReg L (statement P Q r) (statement T Q r) (T.star F)) := by
  refine CallDomain.tighten (v := .unit) (V := T.wk) (X := P.wk) (fun γ => ht γ.1) ?_ ?_ ?_ d
  · intro γ w a p b q x y j k hp hq
    obtain rfl : p = q := he γ hp hq
    exact ⟨rfl, join_cancel j k⟩
  · exact fun γ _ hp _ hq => he γ (ht γ hp) (ht γ hq)
  · exact fun _ _ ⟨p, f, hp, _, j⟩ => ⟨p, f, hp, trivial, j⟩

theorem zero : Comparisons N 0 := by
  intro s ic il ir Δ σ U hg
  change Subst s.Γ Δ at σ
  have c := ic σ U hg
  have l := il σ U hg
  have r := ir σ U hg
  simp only [restrict, Site.equation, Site.left, Site.right, Site.produce, statement,
    RTm.subst, csubst, subst_skip, subst_ren_wk_lift] at c l r ⊢
  rw [star_right_comm _ _ U] at l r ⊢
  have he : HeapTypicality.Exact (s.P.substS σ) := fun δ => s.exactPre _
  have ht : ((s.P.substS σ).star U).Entails (s.P.substS σ) := fun δ w h => ((mem hg.1 _ δ w).mp h).1
  obtain ⟨r', e⟩ := cut (Q := s.Q.substS σ.lift.lift) (r := s.r.subst σ.lift) he ht r
  refine .transReg ?_ (.symmReg e)
  exact .replace (s.r.subst σ.lift) (.narrowReg c (.arr (exit hg) (Fx.le_refl _))) s.nb
    (fun δ _ p _ q => he δ (ht δ p) (ht δ q)) (subst_noChoice s.uniquePost σ) (fun a => ⟨a, rfl⟩) l r'

end SSA.BasePreservation.AddressTest.Proofs
