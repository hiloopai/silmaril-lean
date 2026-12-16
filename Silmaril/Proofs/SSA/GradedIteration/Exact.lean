module

public import Silmaril.SSA.GradedIteration.Bounds

public section

namespace Silmaril.Proofs.SSA.GradedIteration

open _root_.SSA _root_.SSA.GradedIteration Grades

universe g
variable {S : Sig} {G : Type g} [SemilatticeSup G] [OrderBot G] (d : Grades S G)
  {Γ : Ctx S} {A : S.Ty} {L M : S.LTy} {P : S.CTy}

theorem control_tab (r : Reg S (M.erase :: Γ) L) :
    d.control (LTm.tab M r) ≤ d.control r := by
  induction M with
  | arr A => exact le_rfl
  | top => exact bot_le
  | prod l m ih jh =>
    apply sup_le
    · simpa only [LTm.substTop, Grades.control_subst] using ih (r.substTop (.inl (.var .z)))
    · simpa only [LTm.substTop, Grades.control_subst] using jh (r.substTop (.inr (.var .z)))

theorem controlAt_iff_D (q : G) (t : LTm S Γ L P) :
    d.controlAt q t ↔ d.directAt q t.D := by
  constructor
  · rintro ⟨v, he, hv⟩
    exact ⟨v.D, Eqv.of_LEqv he, (d.direct_D v).le.trans hv⟩
  · rintro ⟨a, he, ha⟩
    let r : Reg S (L.erase :: Γ) L := LTm.dispatch L (.var .z) .stoup
    cases P with
    | reg =>
      exact ⟨a.C r, (Tm.C_eqv he r).trans (RoundTrip.C_D_dispatch t),
        (d.control_C_dispatch a).trans ha⟩
    | lab M =>
      have e := (Tm.C_eqv he r.wk₁).trans (RoundTrip.C_D_dispatch_lab t)
      refine ⟨LTm.tab M (a.C r.wk₁), (LEqv.tab_congr M e).trans (LEqv.tab_dispatch M t),
        (control_tab d _).trans (d.control_Cren a _ _ ha ?_)⟩
      rw [LTm.wk₁, d.control_ren]
      exact (d.control_dispatch _ _).trans bot_le

theorem controlAt_record (K : Ctx S) (q : G) (t : Lbl S Γ L (lty K)) :
    d.controlAt q t ↔ ∀ ⦃B : S.Ty⦄ (x : Var K B), d.controlAt q (LTm.proj x t) := by
  induction K with
  | nil => exact ⟨fun _ _ x => (nomatch x), fun _ => d.controlAt_top t⟩
  | cons A K ih =>
    rw [d.controlAt_prod t, ih (.fst t)]
    constructor
    · rintro ⟨hl, hr⟩ B x
      cases x with
      | z => exact hr
      | s y => exact hl y
    · exact fun h => ⟨fun _ x => h (.s x), h .z⟩

/-- Unpack a bounded representative of the semantic arrow. Packing and
decoding are pure, so the recovered term still has the specified bound. -/
theorem reflect_bound (q : G) (a : Tm S .imp Γ A)
    (h : d.generated q ((Syn.interp S).interp a)) : d.directAt q a := by
  obtain ⟨b, he, hb⟩ := h
  rw [Syn.interp_eq] at he
  have e := Eqv.inst (Syn.kmk_eq_kmk.mp he) (Syn.pack Γ)
  rw [Syn.den_inst, Tm.var_inst, Tm.up_pure] at e
  have e' := (Eqv.app_congr (Syn.dec A) (e.trans (Syn.den_pack a))).trans (Syn.dec_app_enc_app a)
  exact ⟨_, e', by simpa only [Grades.direct_app, Grades.direct_inst] using hb⟩

end Silmaril.Proofs.SSA.GradedIteration
