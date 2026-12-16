module

public import Silmaril.Proofs.SSA.RegionExchange.Code

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

/-- Put both immutable environments into one context for the stoup-let rule. -/
theorem common (γ : C.Env Γ) (δ : C.Env Δ) :
    ∃ (Θ : Ctx S) (ρ : Ren Γ Θ) (σ : Ren Δ Θ) (θ : C.Env Θ),
      C.interp.ren ρ θ = γ ∧ C.interp.ren σ θ = δ := by
  induction Δ with
  | nil =>
    refine ⟨Γ, Ren.id _, (fun _ v => nomatch v), γ, ?_, ?_⟩
    · rw [Interp.ren_id]; rfl
    · cases δ; rfl
  | cons B Δ ih =>
    obtain ⟨Θ, ρ, σ, θ, h, j⟩ := ih δ.1
    refine ⟨B :: Θ, ρ.comp Ren.wk, σ.lift, (θ, δ.2), ?_, ?_⟩
    · rw [Interp.ren_comp, Interp.ren_wk]; exact h
    · rw [Interp.ren_lift]; exact Prod.ext j rfl

theorem at_rename (ρ : Ren Γ Δ) {δ : C.Env Δ} (h : C.interp.ren ρ δ = γ)
    (t : LTm S Γ L P) : atC (t.ren ρ) δ = atC t γ := by
  funext a
  rw [at_ren, h]

theorem at_lift (ρ : Ren Γ Δ) {δ : C.Env Δ} (h : C.interp.ren ρ δ = γ)
    (t : LTm S (B :: Γ) L P) (b : C.Exit (.arr B)) :
    atC (C := C) (t.ren ρ.lift) (δ, b) = atC (C := C) t (γ, b) := by
  apply at_rename
  rw [Interp.ren_lift]
  exact Prod.ext h rfl

theorem at_weaken (t : LTm S Γ L P) (γ : C.Env Γ) (b : C.Exit (.arr B)) :
    atC (C := C) (t.wk (B := B)) (γ, b) = atC t γ := funext (at_wk t γ b)

theorem at_beta (t : LTm S Γ M P) (k : Lbl S Γ L M) (γ : C.Env Γ) (x : C.Arg P) :
    atC (.slet k t) γ x = atC (t.ssubst k) γ x := step (.plain (.slet_beta k t))

/-- Close a label's argument into the context by dispatching on its tag. -/
theorem asReg (t : LTm S Γ M P) (k : Lbl S Γ L M) (γ : C.Env Γ) (x : C.Arg P) :
    ∃ (Θ : Ctx S) (r : Reg S Θ M) (j : Lbl S Θ L M) (θ : C.Env Θ),
      atC r θ .unit = atC t γ x ∧ atC j θ = atC k γ ∧
        atC (r.ssubst j) θ .unit = atC (t.ssubst k) γ x := by
  cases P with
  | reg => exact ⟨Γ, t, k, γ, rfl, rfl, rfl⟩
  | lab N =>
    refine ⟨N.erase :: Γ, LTm.dispatch N (.var .z) t.wk, k.wk, (γ, x),
      ?_, at_weaken k γ x, ?_⟩
    · rw [at_dispatch, at_wk]
      simp only [Interp.interpP, Interp.var]
      rfl
    · rw [LTm.dispatch_ssubst, ← LTm.wk_ssubst, at_dispatch, at_wk]
      simp only [Interp.interpP, Interp.var]
      rfl

variable {P' : S.CTy} {δ : C.Env Δ} {y : C.Arg P'}
    {t : LTm S Γ M P} {t' : LTm S Δ M P'} {k : Lbl S Γ L M} {k' : Lbl S Δ L M}

theorem eq_serial (e : E G (atC t γ x) (atC t' δ y) U K)
    (d : ∀ a, E G (atC k γ a) (atC k' δ a) (K a) Q) :
    E G (atC (t.ssubst k) γ x) (atC (t'.ssubst k') δ y) U Q := by
  obtain ⟨_, r, j, θ, ht, hk, hu⟩ := asReg t k γ x
  obtain ⟨_, s, l, τ, hs, hl, hv⟩ := asReg t' k' δ y
  obtain ⟨_, ρ, σ, ω, hρ, hσ⟩ := common θ τ
  rw [← hu, ← hv, ← at_rename ρ hρ, ← at_rename σ hσ, LTm.ren_ssubst,
    LTm.ren_ssubst, ← at_beta, ← at_beta]
  rw [← ht, ← hs, ← at_rename ρ hρ, ← at_rename σ hσ] at e
  rw [← hk, ← hl, ← at_rename ρ hρ, ← at_rename σ hσ] at d
  exact eq_cls.mpr (.slet K (eq_cls.mp e) (fun a => eq_cls.mp (d a)))

theorem serial_of_typed (h : atC t γ x = atC t' δ y) (j : atC k γ = atC k' δ)
    (d : C.Der false (t.ssubst k) γ x U Q) :
    E G (atC (t.ssubst k) γ x) (atC (t'.ssubst k') δ y) U Q := by
  have dt := der_need d
  unfold Spec.need at dt
  rw [eval_ssubst] at dt
  refine eq_serial (K := fun a => C.need k γ a Q) ?_ ?_
  · rw [← h]; exact E.refl (typed_cls.mpr (der_iff.mpr dt))
  · intro a
    rw [← j]; exact E.refl (typed_cls.mpr (need_der k γ a Q))

theorem serial_congr (h : atC t γ x = atC t' δ y) (j : atC k γ = atC k' δ) :
    atC (t.ssubst k) γ x = atC (t'.ssubst k') δ y := by
  apply cls_eq.mpr
  rintro G U Q (d | d)
  · exact eq_cls.mp (serial_of_typed h j d)
  · exact eq_cls.mp (serial_of_typed h.symm j.symm d).symm

/-- Stoup substitution on represented terms and representable continuations.
Its value at a representable pair is a single administrative class. -/
def bind (a : Code C M) (b : C.Exit M → Code C L) : Code C L :=
  {p | ∃ (Γ : Ctx S) (P : S.CTy) (t : LTm S Γ M P) (k : Lbl S Γ L M) (γ : C.Env Γ)
    (x : C.Arg P), atC t γ x = a ∧ atC k γ = b ∧ p ∈ atC (t.ssubst k) γ x}

theorem at_sub (t : LTm S Γ M P) (k : Lbl S Γ L M) (γ : C.Env Γ) (x : C.Arg P) :
    atC (t.ssubst k) γ x = bind (atC t γ x) (atC k γ) := by
  ext p
  constructor
  · exact fun hp => ⟨Γ, P, t, k, γ, x, rfl, rfl, hp⟩
  · rintro ⟨_, _, _, _, _, _, h, j, hp⟩
    rw [serial_congr h j] at hp
    exact hp

theorem at_slet (k : Lbl S Γ L M) (t : LTm S Γ M P) (γ : C.Env Γ) (x : C.Arg P) :
    atC (.slet k t) γ x = bind (atC t γ x) (atC k γ) := by
  rw [at_beta, at_sub]

end Silmaril.SSA.RegionExchange.Proofs
