module

public import Silmaril.Semantics.SparcTso.Execution.Defs
public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Basic
public import Silmaril.Proofs.Semantics.SparcTso.Footprint.Env
public import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms

/-!
# Proofs: executions of pomsets

* Only finite pomsets have linearisations, hence executions.
* Executions start and end in finite states, and preserve empty buffers.
* Every footstep's effect lies in the domain of its requirement, and every
  location an event of `P` touches has its buffer location in the requirement.
  Consequently an execution of `P` starts from a state whose buffer at every
  touched location is `v₀`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Execution

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Footprint

universe u u' v w

variable {Loc : Type v} {Val : Type w}

theorem lin_finite {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Lin P Λ) :
    Finite P.E := by
  choose f hf using fun e => (h.1.1 e).exists
  exact Finite.of_injective f fun a b hab => by
    have := (hf a).symm.trans (hab ▸ hf b)
    exact Sum.inl_injective this

theorem zeta_upd {σ τ : BState Loc Val} (hσ : Zeta σ) (hτ : Zeta τ) : Zeta (upd σ τ) := by
  intro x e h
  rw [Footprint.upd_apply] at h
  cases hτx : τ (.buf x) with
  | some c => rw [hτx] at h; cases h; exact hτ x _ hτx
  | none => rw [hτx] at h; exact hσ x e (by simpa using h)

theorem upd_upd_self (σ τ : BState Loc Val) : upd σ (upd σ τ) = upd σ τ := by
  funext l
  simp only [Footprint.upd_apply]
  cases τ l <;> cases σ l <;> rfl

/-! ## Domains of footsteps -/

/-- `dom τ ⊆ dom σ`. -/
def DomOk (s : Footstep Loc Val) : Prop := ∀ l, (s.2 l).isSome → (s.1 l).isSome

theorem domOk_seq {s₁ s₂ : Footstep Loc Val} (h₁ : DomOk s₁) (h₂ : DomOk s₂) :
    DomOk (s₁.seq s₂) := by
  intro l hl
  simp only [Footstep.seq, Footprint.upd_apply, union_apply, sdiff_apply] at hl ⊢
  cases ht₁ : s₁.2 l with
  | some _ =>
    have := h₁ l (by simp [ht₁])
    cases hs₁ : s₁.1 l <;> simp_all
  | none =>
    cases ht₂ : s₂.2 l with
    | none => simp_all
    | some _ =>
      have := h₂ l (by simp [ht₂])
      cases hs₁ : s₁.1 l <;> cases hs₂ : s₂.1 l <;> simp_all

theorem domOk_seqFp {A B : Set (Footstep Loc Val)} (hA : ∀ s ∈ A, DomOk s)
    (hB : ∀ s ∈ B, DomOk s) : ∀ s ∈ seqFp A B, DomOk s := by
  rintro _ ⟨s₁, h₁, s₂, h₂, -, rfl⟩
  exact domOk_seq (hA s₁ h₁) (hB s₂ h₂)

theorem buf_seqFp_left {A B : Set (Footstep Loc Val)} {x : Loc}
    (hA : ∀ s ∈ A, (s.1 (.buf x)).isSome) : ∀ s ∈ seqFp A B, (s.1 (.buf x)).isSome := by
  rintro _ ⟨s₁, h₁, s₂, -, -, rfl⟩
  have := hA s₁ h₁
  simp only [Footstep.seq, union_apply]
  cases hs : s₁.1 (.buf x) <;> simp_all

theorem buf_seqFp_right {A B : Set (Footstep Loc Val)} {x : Loc}
    (hA : ∀ s ∈ A, s.2 (.buf x) = none) (hB : ∀ s ∈ B, (s.1 (.buf x)).isSome) :
    ∀ s ∈ seqFp A B, (s.1 (.buf x)).isSome := by
  rintro _ ⟨s₁, h₁, s₂, h₂, -, rfl⟩
  have := hB s₂ h₂
  simp only [Footstep.seq, union_apply, sdiff_apply, hA s₁ h₁]
  cases hs : s₁.1 (.buf x) <;> simp_all

variable [DecidableEq Loc]

theorem domOk_envFp (L : List (Loc × Val)) : ∀ s ∈ envFp L, DomOk s := by
  intro s hs l hl
  have := Footprint.envFp_dom_eq hs
  change l ∈ s.1.dom
  rw [this]; exact hl

theorem domOk_footprint (a : Act Loc Val) : ∀ s ∈ a.footprint, DomOk s := by
  intro s hs l hl
  cases a with
  | read x v =>
    rcases hs with rfl | ⟨n, rfl⟩ <;> simp at hl
  | bufWrite x v =>
    obtain ⟨v', n, rfl⟩ := hs
    cases l <;> simp_all [bf]
  | write x v =>
    obtain ⟨v', v'', n, rfl⟩ := hs
    cases l <;> simp_all [gl, bf]
  | skip => cases hs; simp [BState.empty] at hl

theorem fp_domOk {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : DomOk s := by
  induction h with
  | act P e _ L₁ L₂ s hs =>
    exact domOk_seqFp (domOk_seqFp (domOk_envFp L₁) (domOk_footprint _)) (domOk_envFp L₂) s hs
  | seq P D _ _ _ s₁ s₂ _ _ _ ih₁ ih₂ => exact domOk_seq ih₁ ih₂
  | par P D _ _ s₁ s₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro l hl
    simp only [union_apply] at hl ⊢
    cases h₁ : s₁.2 l with
    | some _ =>
      have := ih₁ l (by simp [h₁])
      cases hs : s₁.1 l <;> simp_all
    | none =>
      have := ih₂ l (by simpa [h₁] using hl)
      cases hs : s₁.1 l <;> simp_all

/-! ## Buffer locations of touched locations -/

theorem buf_footprint {a : Act Loc Val} {x : Loc} (ha : a.loc = some x) :
    ∀ s ∈ a.footprint, (s.1 (.buf x)).isSome := by
  intro s hs
  cases a with
  | read y v =>
    cases ha
    rcases hs with rfl | ⟨n, rfl⟩ <;> simp [gl, bf]
  | bufWrite y v =>
    cases ha; obtain ⟨v', n, rfl⟩ := hs; simp [bf]
  | write y v =>
    cases ha; obtain ⟨v', v'', n, rfl⟩ := hs; simp [gl, bf]
  | skip => cases ha

/-- Every location touched by an event of `P` has its buffer location in the
requirement of each footstep of `⟦P⟧_Λ`. -/
theorem fp_buf {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : ∀ (e : P.E) (x : Loc), (P.label e).loc = some x →
      (s.1 (.buf x)).isSome := by
  induction h with
  | act P e he L₁ L₂ s hs =>
    intro e' x hx
    obtain rfl := he e'
    exact buf_seqFp_left (buf_seqFp_right (fun t ht => (envFp_no_buf ht x).2)
      (buf_footprint hx)) s hs
  | seq P D _ _ _ s₁ s₂ h₁ _ _ ih₁ ih₂ =>
    intro e x hx
    simp only [Footstep.seq, union_apply, sdiff_apply]
    by_cases hD : D e
    · have := ih₁ ⟨e, hD⟩ x hx
      cases hs : s₁.1 (.buf x) <;> simp_all
    · have h₂ := ih₂ ⟨e, hD⟩ x hx
      have hd := fp_domOk h₁ (.buf x)
      cases hs : s₁.1 (.buf x) <;> cases ht : s₁.2 (.buf x) <;> simp_all
  | par P D _ _ s₁ s₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro e x hx
    simp only [union_apply]
    by_cases hD : D e
    · have := ih₁ ⟨e, hD⟩ x hx
      cases hs : s₁.1 (.buf x) <;> simp_all
    · have := ih₂ ⟨e, hD⟩ x hx
      cases hs : s₁.1 (.buf x) <;> simp_all

/-! ## Executions -/

theorem exec_finite_events {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : Finite P.E := by
  obtain ⟨-, Λ, hΛ, -⟩ := h
  exact lin_finite hΛ

theorem exec_finite {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : r.1.Finite ∧ r.2.Finite := by
  obtain ⟨hσ, Λ, -, s, ⟨hs, -⟩, -, he⟩ := h
  exact ⟨hσ, he ▸ finite_upd hσ (PomsetFootprint.finite hs).2⟩

theorem exec_zeta {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) (hz : Zeta r.1) : Zeta r.2 := by
  obtain ⟨-, Λ, -, s, ⟨-, -, hτ⟩, -, he⟩ := h
  exact he ▸ zeta_upd hz hτ

omit [DecidableEq Loc] in
theorem lin_iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)} (e : Iso P Q)
    {Λ : List (Slot P)} (h : Lin P Λ) : Lin Q (Λ.map (Slot.map e)) := by
  refine ⟨(Gamma.iso_iff e Λ).2 h.1, fun w hw => ?_⟩
  obtain ⟨a, ha, haw⟩ := List.mem_map.1 hw
  cases a with
  | inl _ => cases haw
  | inr w' => cases haw; exact h.2 _ ha

theorem exec_iso_subset {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) : Exec P ⊆ Exec Q := by
  rintro r ⟨hσ, Λ, hΛ, s, ⟨hs, hz⟩, hsub, he⟩
  exact ⟨hσ, _, lin_iso e hΛ, s, ⟨(FP.iso_iff e Λ s).2 hs, hz⟩, hsub, he⟩

theorem exec_iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) : Exec P = Exec Q :=
  Set.Subset.antisymm (exec_iso_subset e) (exec_iso_subset e.symm)

theorem exec_upd {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : upd r.1 r.2 = r.2 := by
  obtain ⟨-, Λ, -, s, -, -, he⟩ := h
  rw [he, upd_upd_self]

theorem exec_buf {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) (e : P.E) {x : Loc} (hx : (P.label e).loc = some x) :
    r.1 (.buf x) = some .zero := by
  obtain ⟨-, Λ, -, s, ⟨hs, hz, -⟩, hsub, -⟩ := h
  have := fp_buf hs e x hx
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 this
  rw [hsub _ _ hc, hz x c hc]

theorem validPhase_iff (t : Phased.Triple Loc Val (BState Loc Val)) :
    Phased.ValidPhase Exec t ↔ (t.1, t.2.2) ∈ Exec t.2.1 :=
  ⟨fun h => h.2, fun h => ⟨exec_finite_events h, h⟩⟩

theorem chain_next {σ : BState Loc Val} {t : ℕ → Phased.Triple Loc Val (BState Loc Val)}
    (h : Phased.Chain Exec BState.upd σ t) (i : ℕ) : (t (i + 1)).1 = (t i).2.2 := by
  rw [(h.2 i).2]
  exact exec_upd (h.2 i).1.2

end Silmaril.Proofs.Semantics.SparcTso.Execution
