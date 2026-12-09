module

public import Silmaril.X86.MemoryModel.SparcTsoSC.ProgramOrder.Defs
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Concurrent

/-!
# SC bridge for the program-order denotation: proofs

SC linearisations of `P₁ · P₂` (concatenation) are exactly appends of SC
linearisations of `P₁` and `P₂`; with the shuffle lemmas for `∥` this gives the
compositional laws of `scTraces` over `Cmd.ppo`.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC
open Silmaril.Memory (shuffles)

universe u v w

variable {Tid : Type v} {Addr Val : Type u}

local notation "Ev" => Silmaril.Memory.Event Tid Addr Val

section Concat

variable {P₁ P₂ : Pomset.{w} (Act Addr Val)}

/-- `(P₁ · P₂) \ inl m ≅ (P₁ \ m) · P₂`. -/
def concatEraseLeft (m : P₁.E) :
    Pomset.Iso ((Pomset.concat P₁ P₂).induced (· ≠ .inl m))
      (Pomset.concat (P₁.induced (· ≠ m)) P₂) where
  toEquiv :=
    { toFun
        | ⟨.inl a, h⟩ => .inl ⟨a, fun e => h (e ▸ rfl)⟩
        | ⟨.inr b, _⟩ => .inr b
      invFun
        | .inl a => ⟨.inl a.1, fun e => a.2 (Sum.inl.inj e)⟩
        | .inr b => ⟨.inr b, Sum.inr_ne_inl⟩
      left_inv := by rintro ⟨a | b, h⟩ <;> rfl
      right_inv := by rintro (a | b) <;> rfl }
  lt_iff := by rintro ⟨a | a, _⟩ ⟨b | b, _⟩ <;> rfl
  label_eq := by rintro ⟨a | a, _⟩ <;> rfl

/-- With no left events, `P₁ · P₂ ≅ P₂`. -/
def concatOfEmpty (h : IsEmpty P₁.E) : Pomset.Iso (Pomset.concat P₁ P₂) P₂ where
  toEquiv :=
    { toFun
        | .inl a => (h.false a).elim
        | .inr b => b
      invFun := .inr
      left_inv := by rintro (a | b); exacts [(h.false a).elim, rfl]
      right_inv _ := rfl }
  lt_iff := by
    rintro (a | a) (b | b)
    · exact (h.false a).elim
    · exact (h.false a).elim
    · exact (h.false b).elim
    · rfl
  label_eq := by rintro (a | a); exacts [(h.false a).elim, rfl]

theorem concat_of_append {l r : List Ev} :
    ∀ {P₁ : Pomset.{w} (Act Addr Val)}, SCLinearization P₁ l → SCLinearization P₂ r →
      Nonempty (SCLinearization (Pomset.concat P₁ P₂) (l ++ r)) := by
  induction l with
  | nil =>
    intro P₁ L₁ L₂
    exact ⟨ofIso L₂ (concatOfEmpty ⟨fun a => (L₁.enum.symm a).elim0⟩).symm⟩
  | cons x l ih =>
    intro P₁ L₁ L₂
    obtain ⟨L⟩ := ih (tail L₁ _ rfl) L₂
    refine ⟨cons (.inl (L₁.enum 0)) ?_ (tail_label L₁ rfl) (ofIso L (concatEraseLeft _).symm)⟩
    rintro (b | b) hb
    · exact tail_minimal L₁ rfl b hb
    · exact hb

theorem append_of_concat {es : List Ev} :
    ∀ {P₁ : Pomset.{w} (Act Addr Val)}, SCLinearization (Pomset.concat P₁ P₂) es →
      ∃ l r, es = l ++ r ∧ Nonempty (SCLinearization P₁ l) ∧
        Nonempty (SCLinearization P₂ r) := by
  induction es with
  | nil =>
    intro P₁ L
    exact ⟨[], [], rfl, ⟨nil ⟨fun a => (L.enum.symm (.inl a)).elim0⟩⟩,
      ⟨nil ⟨fun a => (L.enum.symm (.inr a)).elim0⟩⟩⟩
  | cons e es ih =>
    intro P₁ L
    rcases h0 : L.enum 0 with m | m
    · obtain ⟨l, r, rfl, ⟨L₁⟩, hr⟩ := ih (ofIso (tail L _ h0) (concatEraseLeft m))
      exact ⟨e :: l, r, rfl,
        ⟨cons m (fun a ha => tail_minimal L h0 (.inl a) ha) (tail_label L h0) L₁⟩, hr⟩
    · have hempty : IsEmpty P₁.E := ⟨fun a => by
        let b : (Pomset.concat P₁ P₂).E := .inl a
        have hb : L.enum (L.enum.symm b) = b := L.enum.apply_symm_apply b
        have := L.extends_po (L.enum.symm b) 0 (by rw [hb, h0]; trivial)
        exact Fin.not_lt_zero _ this⟩
      exact ⟨[], e :: es, rfl, ⟨nil hempty⟩, ⟨ofIso L (concatOfEmpty hempty)⟩⟩

theorem finite_of_scLinearization {P : Pomset.{w} (Act Addr Val)} {es : List Ev}
    (L : SCLinearization P es) : Finite P.E :=
  Finite.of_equiv _ L.enum

theorem finite_left_of_seq {es : List Ev} (L : SCLinearization (Pomset.seq P₁ P₂) es) :
    Finite P₁.E := by
  have := finite_of_scLinearization L
  exact Finite.of_injective (β := (Pomset.seq P₁ P₂).E)
    (fun a => ⟨.inl a, .inl rfl⟩) (fun a b h => Sum.inl.inj (congrArg Subtype.val h))

end Concat

/-! ## Laws of `scTraces` -/

section Laws

variable {S S₁ S₂ : Set (TPomset Addr Val)}

theorem mem_scTraces_single {a : Act Addr Val} {es : List Ev} :
    es ∈ scTraces {Pomset.single a} ↔ ∃ e, es = [e] ∧ eventAct e = a := by
  constructor
  · rintro ⟨P, rfl, ⟨L⟩⟩
    have hlen : es.length = 1 := by
      simpa using Fintype.card_congr (α := Fin es.length) (β := PUnit) L.enum
    match es, hlen, L with
    | [e], _, L => exact ⟨e, rfl, (L.label_enum 0).symm⟩
  · rintro ⟨e, rfl, he⟩
    exact ⟨_, rfl, ⟨
      { enum :=
          { toFun _ := PUnit.unit
            invFun _ := 0
            left_inv i := Fin.ext (by have := i.isLt; simp at this ⊢)
            right_inv _ := rfl }
        label_enum i := by
          rcases i with ⟨_ | n, hn⟩
          · exact he.symm
          · simp at hn
        extends_po _ _ h := h.elim }⟩⟩

theorem mem_scTraces_parSet {es : List Ev} :
    es ∈ scTraces (parSet S₁ S₂) ↔
      ∃ l ∈ scTraces (Tid := Tid) S₁, ∃ r ∈ scTraces (Tid := Tid) S₂, es ∈ shuffles l r := by
  constructor
  · rintro ⟨P, ⟨P₁, h₁, P₂, h₂, rfl⟩, ⟨L⟩⟩
    obtain ⟨l, r, ht, hl, hr⟩ := mem_shuffles_of_par L
    exact ⟨l, ⟨P₁, h₁, hl⟩, r, ⟨P₂, h₂, hr⟩, ht⟩
  · rintro ⟨l, ⟨P₁, h₁, ⟨L₁⟩⟩, r, ⟨P₂, h₂, ⟨L₂⟩⟩, ht⟩
    exact ⟨_, ⟨P₁, h₁, P₂, h₂, rfl⟩, par_of_mem_shuffles L₁ L₂ ht⟩

theorem mem_scTraces_seqSet {es : List Ev} :
    es ∈ scTraces (seqSet S₁ S₂) ↔
      ∃ l ∈ scTraces (Tid := Tid) S₁, ∃ r ∈ scTraces (Tid := Tid) S₂, es = l ++ r := by
  constructor
  · rintro ⟨P, ⟨P₁, h₁, P₂, h₂, rfl⟩, ⟨L⟩⟩
    obtain ⟨l, r, rfl, hl, hr⟩ :=
      append_of_concat (ofIso L (Pomset.seqOfFinite P₁ P₂ (finite_left_of_seq L)))
    exact ⟨l, ⟨P₁, h₁, hl⟩, r, ⟨P₂, h₂, hr⟩, rfl⟩
  · rintro ⟨l, ⟨P₁, h₁, ⟨L₁⟩⟩, r, ⟨P₂, h₂, ⟨L₂⟩⟩, rfl⟩
    obtain ⟨L⟩ := concat_of_append L₁ L₂
    exact ⟨_, ⟨P₁, h₁, P₂, h₂, rfl⟩,
      ⟨ofIso L (Pomset.seqOfFinite P₁ P₂ (finite_of_scLinearization L₁)).symm⟩⟩

theorem scTraces_union : scTraces (Tid := Tid) (S₁ ∪ S₂) = scTraces S₁ ∪ scTraces S₂ := by
  ext es
  simp only [Set.mem_union]
  constructor
  · rintro ⟨P, hP | hP, hL⟩
    exacts [.inl ⟨P, hP, hL⟩, .inr ⟨P, hP, hL⟩]
  · rintro (⟨P, hP, hL⟩ | ⟨P, hP, hL⟩)
    exacts [⟨P, .inl hP, hL⟩, ⟨P, .inr hP, hL⟩]

end Laws

/-! ## Commands -/

section Cmd

theorem eventAct_eq_skip {e : Ev} : eventAct e = .skip ↔ ∃ t, e = .fence t := by
  cases e <;> simp [eventAct]

theorem mem_scTraces_skip {es : List Ev} :
    es ∈ scTraces (Cmd.skip (Loc := Addr) (Val := Val)).ppo ↔ ∃ t, es = [.fence t] := by
  rw [Cmd.ppo, mem_scTraces_single]
  constructor
  · rintro ⟨e, rfl, he⟩; obtain ⟨t, rfl⟩ := eventAct_eq_skip.mp he; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨_, rfl, rfl⟩

theorem mem_scTraces_assign {x : Addr} {e : VExp Addr Val} {es : List Ev} :
    es ∈ scTraces (Cmd.assign x e).ppo ↔
      ∃ Q v, (Q, v) ∈ e.ppo ∧ ∃ l ∈ scTraces (Tid := Tid) {Q}, ∃ t, es = l ++ [.store t x v] := by
  constructor
  · rintro ⟨P, ⟨Q, v, hQ, rfl⟩, ⟨L⟩⟩
    obtain ⟨l, r, rfl, hl, ⟨L₂⟩⟩ :=
      append_of_concat (ofIso L (Pomset.seqOfFinite Q _ (finite_left_of_seq L)))
    obtain ⟨e', rfl, he'⟩ := mem_scTraces_single.mp ⟨_, rfl, ⟨L₂⟩⟩
    obtain ⟨t, rfl⟩ := (eventAct_eq_write (e := e')).mp he'
    exact ⟨Q, v, hQ, l, ⟨Q, rfl, hl⟩, t, rfl⟩
  · rintro ⟨Q, v, hQ, l, ⟨Q', hQ', ⟨L₁⟩⟩, t, rfl⟩
    have hQ'' : Q = Q' := (Set.mem_singleton_iff.mp hQ').symm
    subst hQ''
    obtain ⟨_, rfl, ⟨L₂⟩⟩ := mem_scTraces_single.mpr
      (⟨.store t x v, rfl, rfl⟩ : ∃ e', [Silmaril.Memory.Event.store t x v] = [e'] ∧
        eventAct e' = Act.write x v)
    obtain ⟨L⟩ := concat_of_append L₁ L₂
    exact ⟨_, ⟨Q, v, hQ, rfl⟩,
      ⟨ofIso L (Pomset.seqOfFinite Q _ (finite_of_scLinearization L₁)).symm⟩⟩

theorem mem_scRuns_iff_tso [DecidableEq Addr] {c : Cmd Addr Val} {h : Addr → Val} {es : List Ev} :
    es ∈ scRuns c h ↔ ∃ P ∈ c.ppo, ∃ L : SCLinearization P es,
      TsoConsistent P L.order (fun x => some (h x)) := by
  constructor
  · rintro ⟨⟨P, hP, ⟨L⟩⟩, hx⟩
    exact ⟨P, hP, L, tsoConsistent_of_readsLatest L (execution_iff_readsLatest.mp hx)⟩
  · rintro ⟨P, hP, L, hc⟩
    exact ⟨⟨P, hP, ⟨L⟩⟩, execution_iff_readsLatest.mpr (readsLatest_of_tsoConsistent L hc)⟩

/-- `x := v` has exactly the SC runs `δ` then the store. -/
theorem mem_scRuns_assign_val [DecidableEq Addr] {x : Addr} {v : Val} {h : Addr → Val}
    {es : List Ev} :
    es ∈ scRuns (Cmd.assign x (.val v)) h ↔ ∃ t t', es = [.fence t, .store t' x v] := by
  constructor
  · rintro ⟨hes, -⟩
    obtain ⟨Q, v', hQ, l, ⟨_, rfl, hl⟩, t', rfl⟩ := mem_scTraces_assign.mp hes
    simp only [VExp.ppo, Set.mem_singleton_iff, Prod.mk.injEq] at hQ
    obtain ⟨rfl, rfl⟩ := hQ
    obtain ⟨e, rfl, he⟩ := mem_scTraces_single.mp ⟨_, rfl, hl⟩
    obtain ⟨t, rfl⟩ := eventAct_eq_skip.mp he
    exact ⟨t, t', rfl⟩
  · rintro ⟨t, t', rfl⟩
    refine ⟨mem_scTraces_assign.mpr ⟨_, v, rfl, [.fence t], mem_scTraces_single.mpr ⟨_, rfl, rfl⟩,
      t', rfl⟩, Function.update h x v, ?_⟩
    exact .cons (.fence h t) (.cons (.store h t' x v) (.nil _))

end Cmd

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
