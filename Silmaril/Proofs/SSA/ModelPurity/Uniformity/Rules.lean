module

public import Silmaril.SSA.ModelPurity.Uniformity.Defs

public section

namespace Silmaril.SSA.ModelPurity.Proofs

open _root_.SSA EEC

variable {S : Sig} {U W : Side S} {Γ : EEC.Ctx S} {Δ : Stoup S}

theorem iter_unif {A A' B : RTy S.Base} (s : Cmp S Γ Δ A.toC)
    (h : Cmp S Γ (some A.toC) A'.toC)
    (t : Cmp S Γ (some A.toC) (.oplus B.toC A.toC))
    (t' : Cmp S Γ (some A'.toC) (.oplus B.toC A'.toC))
    (ok : (closure U).ret h)
    (square : CEq U (.match_ t (.inl .stoup) (.inr h)) (t'.ssubst h)) :
    CEq U (.iter s t) (.iter (h.ssubst s) t') := by
  obtain ⟨p, hp, eq⟩ := ok
  have changed := square.trans (CEq.ssubst_right t' eq)
  have square' := (CEq.match_congr (.refl t) (.refl (.inl .stoup))
    (.inr_congr eq.symm)).trans changed
  exact (CEq.iter_unif s p t t' hp square').trans
    (.iter_congr (eq.symm.ssubst_left s) (.refl t'))

theorem fix_unif {L A A' : LTy S.Base} (s : Cmp S Γ Δ L.toC)
    (h : Cmp S Γ (some A'.toC) A.toC)
    (t : Cmp S Γ (some (.with_ L.toC A.toC)) A.toC)
    (t' : Cmp S Γ (some (.with_ L.toC A'.toC)) A'.toC)
    (ok : (closure U).lab h)
    (square : CEq U (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t')) :
    CEq U (.fix s t) (h.ssubst (.fix s t')) := by
  obtain ⟨p, hp, eq⟩ := ok
  have changed := square.trans (eq.ssubst_left t')
  have square' := (CEq.ssubst_right t (.pair_congr (.refl (.fst .stoup))
    (eq.symm.ssubst_left (.snd .stoup)))).trans changed
  exact (CEq.fix_unif s p t t' hp square').trans (eq.symm.ssubst_left _)


-- Equations and congruences are shared. Only the two uniformity
-- constructors require replacing the given map by a representative.
mutual
theorem liftV (inc : Included U (closure W)) : ∀ {Γ : EEC.Ctx S} {A : VTy S.Base} {v w : Val S Γ A},
    VEq U v w → VEq W v w
  | _, _, _, _, .refl v => .refl v
  | _, _, _, _, .symm h => .symm (liftV inc h)
  | _, _, _, _, .trans h k => .trans (liftV inc h) (liftV inc k)
  | _, _, _, _, .pair_congr h k => .pair_congr (liftV inc h) (liftV inc k)
  | _, _, _, _, .pop_congr p h => .pop_congr p (liftV inc h)
  | _, _, _, _, .inl_congr h => .inl_congr (liftV inc h)
  | _, _, _, _, .inr_congr h => .inr_congr (liftV inc h)
  | _, _, _, _, .llam_congr h => .llam_congr (liftC inc h)
  | _, _, _, _, .let_congr h k => .let_congr (liftV inc h) (liftV inc k)
  | _, _, _, _, .letpair_congr h k => .letpair_congr (liftV inc h) (liftV inc k)
  | _, _, _, _, .case_congr h k l => .case_congr (liftV inc h) (liftV inc k) (liftV inc l)
  | _, _, _, _, .abort_congr h => .abort_congr (liftV inc h)
  | _, _, _, _, .lolli_eta v => .lolli_eta v
  | _, _, _, _, .pair_beta v w e => .pair_beta v w e
  | _, _, _, _, .pair_eta v e => .pair_eta v e
  | _, _, _, _, .case_beta_l v e e' => .case_beta_l v e e'
  | _, _, _, _, .case_beta_r v e e' => .case_beta_r v e e'
  | _, _, _, _, .case_eta v e => .case_eta v e
  | _, _, _, _, .zero_eta v e => .zero_eta v e
  | _, _, _, _, .unit_eta v => .unit_eta v
  | _, _, _, _, .let_beta v e => .let_beta v e

theorem liftC (inc : Included U (closure W)) : ∀ {Γ : EEC.Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t s : Cmp S Γ Δ P},
    CEq U t s → CEq W t s
  | _, _, _, _, _, .refl t => .refl t
  | _, _, _, _, _, .symm h => .symm (liftC inc h)
  | _, _, _, _, _, .trans h k => .trans (liftC inc h) (liftC inc k)
  | _, _, _, _, _, .let_congr h k => .let_congr (liftV inc h) (liftC inc k)
  | _, _, _, _, _, .letpair_congr h k => .letpair_congr (liftV inc h) (liftC inc k)
  | _, _, _, _, _, .case_congr h k l => .case_congr (liftV inc h) (liftC inc k) (liftC inc l)
  | _, _, _, _, _, .abort_congr h => .abort_congr (liftV inc h)
  | _, _, _, _, _, .lapp_congr h k => .lapp_congr (liftV inc h) (liftC inc k)
  | _, _, _, _, _, .slet_congr h k => .slet_congr (liftC inc h) (liftC inc k)
  | _, _, _, _, _, .letstar_congr h k => .letstar_congr (liftC inc h) (liftC inc k)
  | _, _, _, _, _, .tens_congr h k => .tens_congr (liftV inc h) (liftC inc k)
  | _, _, _, _, _, .lettens_congr h k => .lettens_congr (liftC inc h) (liftC inc k)
  | _, _, _, _, _, .lam_congr h => .lam_congr (liftC inc h)
  | _, _, _, _, _, .app_congr h k => .app_congr (liftC inc h) (liftV inc k)
  | _, _, _, _, _, .pair_congr h k => .pair_congr (liftC inc h) (liftC inc k)
  | _, _, _, _, _, .fst_congr h => .fst_congr (liftC inc h)
  | _, _, _, _, _, .snd_congr h => .snd_congr (liftC inc h)
  | _, _, _, _, _, .inl_congr h => .inl_congr (liftC inc h)
  | _, _, _, _, _, .inr_congr h => .inr_congr (liftC inc h)
  | _, _, _, _, _, .match_congr h k l => .match_congr (liftC inc h) (liftC inc k) (liftC inc l)
  | _, _, _, _, _, .absurd_congr h => .absurd_congr (liftC inc h)
  | _, _, _, _, _, .opd_congr f h => .opd_congr f (liftV inc h)
  | _, _, _, _, _, .opl_congr f h k => .opl_congr f (liftV inc h) (liftC inc k)
  | _, _, _, _, _, .iter_congr h k => .iter_congr (liftC inc h) (liftC inc k)
  | _, _, _, _, _, .fix_congr h k => .fix_congr (liftC inc h) (liftC inc k)
  | _, _, _, _, _, .lolli_beta t u => .lolli_beta t u
  | _, _, _, _, _, .one_beta u => .one_beta u
  | _, _, _, _, _, .one_eta t u => .one_eta t u
  | _, _, _, _, _, .tens_beta v t u => .tens_beta v t u
  | _, _, _, _, _, .tens_eta t u => .tens_eta t u
  | _, _, _, _, _, .arr_beta t v => .arr_beta t v
  | _, _, _, _, _, .arr_eta t => .arr_eta t
  | _, _, _, _, _, .fst_pair t u => .fst_pair t u
  | _, _, _, _, _, .snd_pair t u => .snd_pair t u
  | _, _, _, _, _, .with_eta t => .with_eta t
  | _, _, _, _, _, .top_eta t => .top_eta t
  | _, _, _, _, _, .match_beta_l t u₁ u₂ => .match_beta_l t u₁ u₂
  | _, _, _, _, _, .match_beta_r t u₁ u₂ => .match_beta_r t u₁ u₂
  | _, _, _, _, _, .match_eta t u => .match_eta t u
  | _, _, _, _, _, .empty_eta t u => .empty_eta t u
  | _, _, _, _, _, .pair_beta v w e => .pair_beta v w e
  | _, _, _, _, _, .pair_eta v e => .pair_eta v e
  | _, _, _, _, _, .case_beta_l v e e' => .case_beta_l v e e'
  | _, _, _, _, _, .case_beta_r v e e' => .case_beta_r v e e'
  | _, _, _, _, _, .case_eta v e => .case_eta v e
  | _, _, _, _, _, .zero_eta v e => .zero_eta v e
  | _, _, _, _, _, .let_beta v e => .let_beta v e
  | _, _, _, _, _, .slet_beta t u => .slet_beta t u
  | _, _, _, _, _, .iter_beta s t => .iter_beta s t
  | _, _, _, _, _, .iter_nat s t u => .iter_nat s t u
  | _, _, _, _, _, .iter_codiag s t => .iter_codiag s t
  | _, _, _, _, _, .iter_unif s h t t' ok square => iter_unif s h t t' (inc.ret h ok) (liftC inc square)
  | _, _, _, _, _, .fix_beta s t => .fix_beta s t
  | _, _, _, _, _, .fix_nat s u t => .fix_nat s u t
  | _, _, _, _, _, .fix_diag s t => .fix_diag s t
  | _, _, _, _, _, .fix_unif s h t t' ok square => fix_unif s h t t' (inc.lab h ok) (liftC inc square)

end

end Silmaril.SSA.ModelPurity.Proofs
