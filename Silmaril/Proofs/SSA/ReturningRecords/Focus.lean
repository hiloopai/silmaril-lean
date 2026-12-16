module

public import Silmaril.Proofs.SSA.ReturningRecords.Paths
public import Silmaril.Proofs.SSA.ReturningRecords.Values

/-! A continuation consumes one symbolic exit. It must continue to
work under the binders introduced by the preceding heap actions. -/

@[expose] public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std RecordSaturation Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Θ : Ctx sig}
  {l k m : sig.LTy} {p : sig.CTy}

def Normalizes (r : Reg sig Γ l) : Prop :=
  ∃ s, Straight s ∧ LEqv r s

theorem Normalizes.before {r s : Reg sig Γ l} (h : Normalizes s) (e : LEqv r s) : Normalizes r :=
  let ⟨t, ht, d⟩ := h
  ⟨t, ht, e.trans d⟩

def Focus : {k : sig.LTy} → Lbl sig Γ l k → (model N).lab k → Prop
  | .arr _, t, x => ∀ v, Matches v x → Normalizes (.app t v)
  | .prod _ _, t, .inl x => Focus (.fst t) x
  | .prod _ _, t, .inr x => Focus (.snd t) x
  | .top, _, x => x.elim

theorem Focus.before {t u : Lbl sig Γ l k} {x : (model N).lab k} (h : Focus u x)
    (e : LEqv t u) : Focus t x := by
  induction k with
  | top => exact x.elim
  | arr => exact fun v hv => (h v hv).before (.app_congr e (.refl _))
  | prod _ _ a b =>
    cases x with
    | inl => exact a h e.fst_congr
    | inr => exact b h e.snd_congr

theorem focus_of_straight {t : Lbl sig Γ l k} (h : Straight t) (x : (model N).lab k) : Focus t x := by
  induction k with
  | top => exact x.elim
  | arr => exact fun v _ => ⟨.app t v, h, .refl _⟩
  | prod _ _ a b =>
    cases x with
    | inl x => exact a (t := .fst t) h x
    | inr x => exact b (t := .snd t) h x

def Ready (t : Lbl sig Γ l k) (x : (model N).lab k) : Prop :=
  ∀ ⦃Δ⦄ (ρ : Ren Γ Δ), Focus (t.ren ρ) x

variable {t u : Lbl sig Γ l k} {x : (model N).lab k}

theorem Ready.here (h : Ready t x) : Focus t x := by
  simpa only [LTm.ren_id] using h (Ren.id Γ)

theorem Ready.ren (h : Ready t x) (ρ : Ren Γ Δ) : Ready (t.ren ρ) x := by
  intro Θ τ
  rw [LTm.ren_ren]
  exact h _

theorem Ready.before (h : Ready u x) (e : LEqv t u) : Ready t x :=
  fun _ ρ => (h ρ).before (e.ren ρ)

theorem Ready.left (h : Ready t x) (v : Lbl sig Γ l m) : Ready (.pair t v) (.inl x) :=
  fun _ ρ => (h ρ).before (.fst_pair _ _)

theorem Ready.right (h : Ready t x) (v : Lbl sig Γ l m) : Ready (.pair v t) (.inr x) :=
  fun _ ρ => (h ρ).before (.snd_pair _ _)

/-- The semantic path specifies tags, not the concrete arguments to the syntactic continuation. -/
def Follows : {p : sig.CTy} → Sem (model N) l p → LTm sig Δ k p → (model N).lab l → Prop
  | .reg, c, r, y => Path c y → Normalizes r
  | .lab _, c, t, y => ∀ x, Path (c x) y → Focus t x

def Simulates (N : Type) [DecidableEq N] [Infinite N] (r : LTm sig Γ l p) : Prop :=
  ∀ ⦃Δ k⦄ {γ : (model N).env Γ} {σ : Subst Γ Δ} {t : Lbl sig Δ k l} {y},
    Fits σ γ → Ready t y → Follows ((realize (model N) r).den γ) ((r.subst σ).ssubst t) y

variable {γ : (model N).env Γ} {σ : Subst Γ Δ} {s : Lbl sig Δ m l} {y : (model N).lab l}

theorem Simulates.call (h : Simulates N t) (hs : Fits σ γ) (hy : Ready s y)
    (p : Path ((realize (model N) t).den γ x) y) : Ready ((t.subst σ).ssubst s) x := by
  intro Θ ρ
  rw [LTm.ren_ssubst, LTm.ren_subst]
  exact h (Fits.ren hs ρ) (hy.ren ρ) x p

theorem Simulates.fix {b : Lbl sig Γ (.prod l k) k} (hb : Simulates N b)
    (hs : Fits σ γ) (hy : Ready s y)
    (p : Path (Tree.dagger ((realize (model N) b).den γ) x) y) :
    Ready (.fix s (b.subst σ)) x := by
  let loop := LTm.fix s (b.subst σ)
  have step {v z} (a : Path ((realize (model N) b).den γ v) z)
      (hz : Ready (.pair s loop) z) : Ready loop v :=
    (hb.call hs hz a).before (.fix_beta _ _)
  have h := p.rounds
  generalize eq : (realize (model N) b).den γ x = c at h
  clear p
  induction h generalizing x with
  | done a => exact step (eq.symm ▸ a) (hy.left loop)
  | more a _ ih => exact step (eq.symm ▸ a) ((ih rfl).right s)

end SSA.ReturningRecords.Proofs
