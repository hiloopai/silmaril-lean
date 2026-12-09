module

public import Silmaril.Proofs.Semantics.SparcTso.Execution.Basic
public import Silmaril.Proofs.Semantics.SparcTso.Execution.Examples
public import Silmaril.Semantics.Pomset.Thms

/-!
# Proofs: executions of sequential compositions

* `Lin` of a list of events is exactly a duplicate-free, covering list that never
  lists an event before a `<_P`-predecessor (`lin_iff_pairwise`), and every
  linearisation has that form (`lin_eq_map`).
* `FP.concat`: the `Seq` rule instantiated at the concrete concatenation `P · Q`,
  with the halves identified with `P` and `Q` by isomorphisms.
* `Lin.concat` and `exec_concat`: `Exec(P) ; Exec(Q) ⊆ Exec(P · Q)`, and hence
  `Exec(P) ; Exec(Q) ⊆ Exec(P;Q)` (`exec_seq`, through `seqOfFinite`).
* `exec_of_chain`: a narrow constructor of executions of chains from `FP.of_chain`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Execution

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Footprint

universe u v w

variable {Loc : Type v} {Val : Type w}

/-! ## Linearisations as lists of events -/

theorem lin_iff_pairwise {P : Pomset.{u} (Act Loc Val)} (es : List P.E) :
    Lin P (es.map .inl) ↔
      es.Nodup ∧ (∀ e, e ∈ es) ∧ es.Pairwise fun a b => ¬ P.lt b a := by
  refine ⟨fun h => ⟨?_, fun e => ?_, ?_⟩, fun ⟨a, b, c⟩ => lin_of_pairwise es a b c⟩
  · refine List.Nodup.of_map (Sum.inl : P.E → Slot P) (List.nodup_iff_injective_get.2 fun i j hij => ?_)
    obtain ⟨e, he⟩ : ∃ e, (es.map Sum.inl).get i = Sum.inl e :=
      ⟨es.get ⟨i, by simpa using i.2⟩, by simp⟩
    obtain ⟨k, -, hk⟩ := h.1.1 e
    exact (hk i he).trans (hk j (hij.symm.trans he)).symm
  · obtain ⟨i, hi, -⟩ := h.1.1 e
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 (hi ▸ List.get_mem _ _)
    exact Sum.inl_injective hae ▸ ha
  · rw [List.pairwise_iff_get]
    intro i j hij hlt
    have := h.1.2 ⟨j, by simp⟩ ⟨i, by simp⟩ (es.get j) (es.get i) (by simp) (by simp) hlt
    have h₁ : (j : ℕ) < i := this
    have h₂ : (i : ℕ) < j := hij
    omega

/-- The events of a list of slots, in order. -/
def events {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P)) : List P.E :=
  Λ.filterMap Sum.getLeft?

theorem lin_eq_map {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Lin P Λ) :
    Λ = (events Λ).map .inl := by
  have h2 := h.2
  induction Λ with
  | nil => rfl
  | cons a Λ ih =>
    cases a with
    | inl e =>
      simp only [events, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons, List.cons.injEq,
        true_and]
      exact ih' Λ (fun w hw => h2 w (List.mem_cons_of_mem _ hw))
    | inr w => exact absurd List.mem_cons_self (h2 w)
where
  ih' : ∀ Λ : List (Slot P), (∀ w, Sum.inr w ∉ Λ) → Λ = (Λ.filterMap Sum.getLeft?).map .inl
    | [], _ => rfl
    | .inl e :: Λ, h => by
      simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons, List.cons.injEq, true_and]
      exact ih' Λ fun w hw => h w (List.mem_cons_of_mem _ hw)
    | .inr w :: _, h => absurd List.mem_cons_self (h w)

theorem lin_concat {P Q : Pomset.{u} (Act Loc Val)} {es₁ : List P.E} {es₂ : List Q.E}
    (h₁ : Lin P (es₁.map .inl)) (h₂ : Lin Q (es₂.map .inl)) :
    Lin (concat P Q)
      ((show List (concat P Q).E from es₁.map Sum.inl ++ es₂.map Sum.inr).map .inl) := by
  rw [lin_iff_pairwise] at h₁ h₂
  refine (lin_iff_pairwise (P := concat P Q) _).2 ?_
  obtain ⟨n₁, a₁, p₁⟩ := h₁
  obtain ⟨n₂, a₂, p₂⟩ := h₂
  refine ⟨?_, fun e => ?_, ?_⟩
  · exact List.nodup_append.2 ⟨n₁.map Sum.inl_injective, n₂.map Sum.inr_injective,
      fun a ha b hb h => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
        cases h⟩
  · cases e with
    | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (a₁ a))
    | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (a₂ b))
  · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 (p₁.imp fun h => h)
    · exact List.pairwise_map.2 (p₂.imp fun h => h)
    · intro a ha b hb
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
      exact fun h => h

/-! ## The `Seq` rule at a concatenation -/

/-- The left half of `P · Q`. -/
def concatLeft (P Q : Pomset.{u} (Act Loc Val)) :
    Iso P ((concat P Q).induced fun s => s.isLeft = true) where
  toEquiv :=
    { toFun a := ⟨.inl a, rfl⟩
      invFun
        | ⟨.inl a, _⟩ => a
        | ⟨.inr _, h⟩ => absurd h (by simp)
      left_inv _ := rfl
      right_inv
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr _, h⟩ => absurd h (by simp) }
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

/-- The right half of `P · Q`. -/
def concatRight (P Q : Pomset.{u} (Act Loc Val)) :
    Iso Q ((concat P Q).induced fun s => ¬ s.isLeft = true) where
  toEquiv :=
    { toFun b := ⟨.inr b, by simp⟩
      invFun
        | ⟨.inr b, _⟩ => b
        | ⟨.inl _, h⟩ => absurd rfl h
      left_inv _ := rfl
      right_inv
        | ⟨.inr _, _⟩ => rfl
        | ⟨.inl _, h⟩ => absurd rfl h }
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

variable [DecidableEq Loc]

theorem fp_concat {P Q : Pomset.{u} (Act Loc Val)} {Λ₁ : List (Slot P)} {Λ₂ : List (Slot Q)}
    {s₁ s₂ : Footstep Loc Val} (h₁ : FP P Λ₁ s₁) (h₂ : FP Q Λ₂ s₂) (ok : SeqOk s₁ s₂) :
    FP (concat P Q) (Λ₁.map (Sum.map Sum.inl id) ++ Λ₂.map (Sum.map Sum.inr id))
      (s₁.seq s₂) := by
  have h₁' := (FP.iso_iff (concatLeft P Q) Λ₁ s₁).2 h₁
  have h₂' := (FP.iso_iff (concatRight P Q) Λ₂ s₂).2 h₂
  have := FP.seq (concat P Q) (fun s => s.isLeft = true)
    (fun a b ha hb => by
      cases a with
      | inr _ => cases ha
      | inl _ => cases b with
        | inl _ => exact absurd rfl hb
        | inr _ => exact trivial)
    _ _ s₁ s₂ h₁' h₂' ok
  convert this using 2
  simp only [List.map_map]
  congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;> cases x <;> rfl

/-! ## State algebra -/

omit [DecidableEq Loc] in
theorem upd_upd (σ τ₁ τ₂ : BState Loc Val) : upd (upd σ τ₁) τ₂ = upd σ (upd τ₁ τ₂) := by
  funext l
  simp only [Footprint.upd_apply]
  cases τ₂ l <;> cases τ₁ l <;> rfl

theorem exec_concat {P Q : Pomset.{u} (Act Loc Val)} {σ σ₁ σ₂ : BState Loc Val}
    (h₁ : (σ, σ₁) ∈ Exec P) (h₂ : (σ₁, σ₂) ∈ Exec Q) : (σ, σ₂) ∈ Exec (concat P Q) := by
  obtain ⟨hσ, Λ₁, hΛ₁, ⟨a₁, t₁⟩, ⟨hs₁, za₁, zt₁⟩, sub₁, he₁⟩ := h₁
  obtain ⟨-, Λ₂, hΛ₂, ⟨a₂, t₂⟩, ⟨hs₂, za₂, zt₂⟩, sub₂, he₂⟩ := h₂
  simp only at hσ za₁ zt₁ sub₁ he₁ za₂ zt₂ sub₂ he₂
  subst he₁ he₂
  have ok : SeqOk (a₁, t₁) (a₂, t₂) := by
    intro l c d hc hd
    have hc' : upd σ t₁ l = some c := by
      simp only [Footprint.upd_apply] at hc ⊢
      cases ht : t₁ l with
      | some _ => simpa [ht] using hc
      | none => simp only [ht, Option.none_or] at hc ⊢; exact sub₁ l c hc
    exact Option.some_injective _ (hc'.symm.trans (sub₂ l d hd))
  have hl₁ : Lin P ((events Λ₁).map .inl) := lin_eq_map hΛ₁ ▸ hΛ₁
  have hl₂ : Lin Q ((events Λ₂).map .inl) := lin_eq_map hΛ₂ ▸ hΛ₂
  have hf₁ : FP P ((events Λ₁).map .inl) (a₁, t₁) := lin_eq_map hΛ₁ ▸ hs₁
  have hf₂ : FP Q ((events Λ₂).map .inl) (a₂, t₂) := lin_eq_map hΛ₂ ▸ hs₂
  refine ⟨hσ, _, lin_concat hl₁ hl₂, Footstep.seq (a₁, t₁) (a₂, t₂), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · convert fp_concat hf₁ hf₂ ok using 2
    refine (List.map_append ..).trans ?_
    congr 1
    · induction events Λ₁ with
      | nil => rfl
      | cons a l ih => exact congrArg (List.cons _) ih
    · induction events Λ₂ with
      | nil => rfl
      | cons a l ih => exact congrArg (List.cons _) ih
  · intro x e he
    simp only [Footstep.seq, union_apply, sdiff_apply] at he
    cases ha : a₁ (.buf x) with
    | some c => rw [ha] at he; cases he; exact za₁ x _ ha
    | none =>
      rw [ha, Option.none_or] at he
      split at he
      · cases he
      · exact za₂ x e he
  · exact zeta_upd zt₁ zt₂
  · intro l c hc
    simp only [Footstep.seq, union_apply, sdiff_apply] at hc
    cases ha : a₁ l with
    | some c' => rw [ha] at hc; cases hc; exact sub₁ l _ ha
    | none =>
      rw [ha, Option.none_or] at hc
      split at hc
      · cases hc
      · rename_i ht
        have := sub₂ l c hc
        simp only [Footprint.upd_apply] at this
        cases ht' : t₁ l with
        | some _ => simp [ht'] at ht
        | none => simpa [ht'] using this
  · exact upd_upd σ t₁ t₂

theorem exec_seq {P Q : Pomset.{u} (Act Loc Val)} {σ σ₁ σ₂ : BState Loc Val}
    (h₁ : (σ, σ₁) ∈ Exec P) (h₂ : (σ₁, σ₂) ∈ Exec Q) : (σ, σ₂) ∈ Exec (seq P Q) := by
  rw [exec_iso (seqOfFinite P Q (exec_finite_events h₁))]
  exact exec_concat h₁ h₂

/-! ## Executions of chains -/

omit [DecidableEq Loc] in
theorem chainEnv_nil_of {P : Pomset.{u} (Act Loc Val)} (segs : List (P.E × List (Loc × Val)))
    (hE : ∀ p ∈ segs, p.2 = []) : chainEnv [] segs = (segs.map Prod.fst).map .inl := by
  induction segs with
  | nil => rfl
  | cons p r ih =>
    have hp := hE p List.mem_cons_self
    have := ih fun q hq => hE q (List.mem_cons_of_mem _ hq)
    simp only [chainEnv, List.map_nil, List.nil_append, List.flatMap_cons] at this ⊢
    rw [hp, this]; rfl

theorem exec_of_chain {P : Pomset.{u} (Act Loc Val)} (segs : List (P.E × List (Loc × Val)))
    (hne : segs ≠ []) (hpw : (segs.map Prod.fst).Pairwise P.lt)
    (hall : ∀ e, e ∈ segs.map Prod.fst) (hE : ∀ p ∈ segs, p.2 = [])
    {s : Footstep Loc Val} (hs : s ∈ chainFp (segs.map fun p => (P.label p.1, p.2)))
    (z₁ : Zeta s.1) (z₂ : Zeta s.2) {σ : BState Loc Val} (hσ : σ.Finite)
    (hsub : BState.Sub s.1 σ) : (σ, upd σ s.2) ∈ Exec P := by
  have hfp := chain_mem segs hne hpw hall [] s (by
    change s ∈ seqFp unitFp _; rwa [SparcTso.unitFp_seqFp])
  rw [chainEnv_nil_of segs hE] at hfp
  refine ⟨hσ, _, lin_of_pairwise _ ?_ hall ?_, s, ⟨hfp, z₁, z₂⟩, hsub, rfl⟩
  · exact hpw.imp fun {_ _} h e => by subst e; exact P.lt_irrefl _ h
  · exact hpw.imp fun h h' => P.lt_irrefl _ (P.lt_trans h h')

end Silmaril.Proofs.Semantics.SparcTso.Execution
