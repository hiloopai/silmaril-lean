module

public import Silmaril.SSA.SSAOrdinary.Paper.Defs

/-!
Adapt Neel Krishnaswami's proof of (R2)(a,b) in `lean/SSA/Ord/Strict.lean`
to a lexical continuation and the Figure 23 fast path.
-/

public section

namespace SSA.Ord.Paper.Proofs

open LTm Tm

variable {S : Sig}

private theorem prefer_correct {ε : Eff} {Γ Δ L : Ctx S} {A : S.Ty}
    {a : Tm S ε Γ A} {ρ : Ren Γ Δ} {r : Rgn S (A :: Δ) L} {q : Rgn S Δ L}
    (h : LEqv q.tr (a.Cren ρ r.tr)) : LEqv (prefer a ρ r q).tr (a.Cren ρ r.tr) := by
  unfold prefer
  split
  · exact .of_eq (Cren_eq_C _ _ _).symm
  · exact h

local macro "paper_anf_eq" : tactic =>
  `(tactic| ((try simp only [Rgn.tr, Tm.C, Rgn.tr_ren]); (try cren_simp); ren_congr))

theorem tr_name : {ε : Eff} → {Γ Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    (ρ : Ren Γ Δ) → (r : Rgn S (A :: Δ) L) → LEqv (name a ρ r).tr (a.Cren ρ r.tr)
  | _, _, _, _, _, .var x, ρ, r => .of_eq (by simp only [name]; paper_anf_eq)
  | _, _, _, _, _, .pop p a, ρ, r => by
      simp only [name]
      apply prefer_correct
      simp only [Tm.Cren]
      exact (tr_name a ρ _).trans (Cren_congr a ρ (.of_eq (by paper_anf_eq)))
  | _, _, _, _, _, .eop f a, ρ, r => by
      simp only [name]
      apply prefer_correct
      simp only [Tm.Cren]
      exact (tr_name a ρ _).trans (Cren_congr a ρ (.of_eq (by paper_anf_eq)))
  | _, _, _, _, _, .let_ a b, ρ, r => by
      simp only [name, Tm.Cren]
      exact (tr_name a ρ _).trans
        (Cren_congr a ρ ((tr_name b _ _).trans (.of_eq (by paper_anf_eq))))
  | _, _, _, _, _, .unit, ρ, r => .of_eq (by simp only [name]; paper_anf_eq)
  | _, _, _, _, _, .pair a b, ρ, r => by
      simp only [name]
      apply prefer_correct
      simp only [Tm.Cren]
      exact (tr_name a ρ _).trans
        (Cren_congr a ρ ((tr_name b _ _).trans (Cren_congr b _ (.of_eq (by paper_anf_eq)))))
  | _, _, _, _, _, .letpair a b, ρ, r => by
      simp only [name, Tm.Cren]
      refine (tr_name a ρ _).trans (Cren_congr a ρ ?_)
      refine LEqv.trans (.of_eq (?_ : _ = LTm.letpair (.var .z)
          (name b (ρ.comp Ren.wk).lift.lift
            (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)).tr))
        (.letpair_congr (.refl _) ((tr_name b _ _).trans (.of_eq ?_)))
      · paper_anf_eq
      · paper_anf_eq
  | _, _, _, _, _, .inl a, ρ, r => by
      simp only [name]
      apply prefer_correct
      simp only [Tm.Cren]
      exact (tr_name a ρ _).trans (Cren_congr a ρ (.of_eq (by paper_anf_eq)))
  | _, _, _, _, _, .inr a, ρ, r => by
      simp only [name]
      apply prefer_correct
      simp only [Tm.Cren]
      exact (tr_name a ρ _).trans (Cren_congr a ρ (.of_eq (by paper_anf_eq)))
  | _, _, _, _, _, .case a b c, ρ, r => by
      simp only [name]
      refine LEqv.trans ?_ (Cren_case a b c ρ _).symm
      refine (tr_name a ρ _).trans (Cren_congr a ρ ?_)
      refine LEqv.trans (.of_eq (?_ : _ = LTm.case (.var .z)
          (name b (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift)).tr
          (name c (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift)).tr))
        (.case_congr (.refl _) ((tr_name b _ _).trans (.of_eq ?_))
          ((tr_name c _ _).trans (.of_eq ?_)))
      · paper_anf_eq
      · paper_anf_eq
      · paper_anf_eq
  | _, _, _, _, _, .abort a, ρ, r => by
      simp only [name]
      apply prefer_correct
      simp only [Tm.Cren]
      exact (tr_name a ρ _).trans (Cren_congr a ρ (.of_eq (by paper_anf_eq)))
  | _, _, _, _, L, .iter (A := A) a b, ρ, r => by
      simp only [name]
      rw [Cren_iter]
      refine (tr_name a ρ _).trans (Cren_congr a ρ ?_)
      rw [LTm.wk, Loop_ren]
      refine wh_loop b _ _ _ _ ((tr_name b _ _).trans (Cren_congr b _ ?_))
      refine LEqv.trans (.of_eq (?_ : _ = LTm.case (.var .z)
          ((r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).lren (Ren.appR [A])).tr
          (.app (proj .z .stoup) (.var .z))))
        (.case_congr (.refl _) ((Rgn.tr_lren _ _).trans (.of_eq ?_)) (.refl _))
      · paper_anf_eq
      · simp only [Rgn.tr_ren, LTm.ren_ren]
        ren_congr

theorem anfLet_eqv {ε : Eff} {Γ : Ctx S} {L : Ctx S} {A : S.Ty} (a : Tm S ε Γ A)
    (r : Rgn S (A :: Γ) L) : Rgn.Eqv (anfLet a r) (.let_ a r) :=
  tr_name a _ r

theorem anf_eqv : {Γ L : Ctx S} → (r : Rgn S Γ L) → Rgn.Eqv (anf r) r
  | _, _, .br ℓ a => by
      refine (anfLet_eqv a _).trans ((Rgn.let_beta a _).trans (.of_eq ?_))
      simp [Rgn.subst, Tm.subst, Subst.cons]
  | _, _, .let_ a r => (anfLet_eqv a _).trans (Rgn.Eqv.let_congr a (anf_eqv r))
  | _, _, .letpair e r => by
      refine (anfLet_eqv e _).trans (Rgn.Eqv.trans ?_ (Rgn.letpair_bind e r).symm)
      refine Rgn.Eqv.let_congr e ?_
      exact Rgn.Eqv.trans (Rgn.Eqv.letpair_congr _ ((anf_eqv r).ren _)) (LEqv.refl _)
  | _, _, .case e r s => by
      refine (anfLet_eqv e _).trans (Rgn.Eqv.trans ?_ (Rgn.case_bind e r s).symm)
      refine Rgn.Eqv.let_congr e ?_
      exact Rgn.Eqv.trans
        (Rgn.Eqv.case_congr _ ((anf_eqv r).ren _) ((anf_eqv s).ren _)) (LEqv.refl _)
  | _, _, .wh N r W => Rgn.Eqv.wh_congr (anf_eqv r) fun _ x => anf_eqv (W x)

end SSA.Ord.Paper.Proofs
