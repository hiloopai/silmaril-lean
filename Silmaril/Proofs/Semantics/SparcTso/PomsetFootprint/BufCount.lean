module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Env
public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Shape
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Proofs: buffer counts (Prop. 3.11) and the buffer domain (Prop. 3.15(3))

For `(σ, τ) ∈ ⟦P⟧_Λ` and a location `x`:
* `x̄ ∈ dom τ` iff `P` has a global write to `x` or a buffer write to `x̄`;
* `x̄ ∈ dom τ` implies `x̄ ∈ dom σ`;
* if `σ(x̄) = v_m` and `τ(x̄) = v'_n`, then `m + b_x = n + g_x`.
All three are proved together by induction on the derivation.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}

/-- `P` has a global write to `x` or a buffer write to `x̄`. -/
def HasW (P : Pomset.{u} (Act Loc Val)) (x : Loc) : Prop :=
  ∃ a v, P.label a = .write x v ∨ P.label a = .bufWrite x v

theorem counts_zero {P : Pomset.{u} (Act Loc Val)} {x : Loc} (h : ¬ HasW P x) :
    bufWriteCount P x = 0 ∧ writeCount P x = 0 := by
  constructor
  · have : IsEmpty {a : P.E // ∃ v, P.label a = .bufWrite x v} :=
      ⟨fun ⟨a, v, hv⟩ => h ⟨a, v, Or.inr hv⟩⟩
    exact Nat.card_of_isEmpty
  · have : IsEmpty {a : P.E // ∃ v, P.label a = .write x v} :=
      ⟨fun ⟨a, v, hv⟩ => h ⟨a, v, Or.inl hv⟩⟩
    exact Nat.card_of_isEmpty

theorem card_split {P : Pomset.{u} (Act Loc Val)} [Finite P.E] (D : P.E → Prop)
    (R : P.E → Prop) :
    Nat.card {a : P.E // R a} = Nat.card {a : (P.induced D).E // R a.1} +
      Nat.card {a : (P.induced fun e => ¬ D e).E // R a.1} := by
  classical
  have e : {a : P.E // R a} ≃ {a : (P.induced D).E // R a.1} ⊕
      {a : (P.induced fun e => ¬ D e).E // R a.1} :=
    (Equiv.sumCompl (fun y : {a : P.E // R a} => D y.1)).symm.trans
      (Equiv.sumCongr
        ((Equiv.subtypeSubtypeEquivSubtypeInter R D).trans
          ((Equiv.subtypeEquivRight fun a => and_comm).trans
            (Equiv.subtypeSubtypeEquivSubtypeInter D R).symm))
        ((Equiv.subtypeSubtypeEquivSubtypeInter R (fun a => ¬ D a)).trans
          ((Equiv.subtypeEquivRight fun a => and_comm).trans
            (Equiv.subtypeSubtypeEquivSubtypeInter (fun a => ¬ D a) R).symm)))
  have : Finite (P.induced D).E := by change Finite {e // D e}; infer_instance
  have : Finite (P.induced fun e => ¬ D e).E := by change Finite {e // ¬ D e}; infer_instance
  rw [Nat.card_congr e, Nat.card_sum]

theorem bufWriteCount_split {P : Pomset.{u} (Act Loc Val)} [Finite P.E] (D : P.E → Prop)
    (x : Loc) : bufWriteCount P x =
      bufWriteCount (P.induced D) x + bufWriteCount (P.induced fun e => ¬ D e) x :=
  card_split D _

theorem writeCount_split {P : Pomset.{u} (Act Loc Val)} [Finite P.E] (D : P.E → Prop)
    (x : Loc) : writeCount P x =
      writeCount (P.induced D) x + writeCount (P.induced fun e => ¬ D e) x :=
  card_split D _

theorem hasW_split (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop) (x : Loc) :
    HasW P x ↔ HasW (P.induced D) x ∨ HasW (P.induced fun e => ¬ D e) x := by
  constructor
  · rintro ⟨a, v, h⟩
    by_cases hD : D a
    · exact Or.inl ⟨⟨a, hD⟩, v, h⟩
    · exact Or.inr ⟨⟨a, hD⟩, v, h⟩
  · rintro (⟨a, v, h⟩ | ⟨a, v, h⟩)
    · exact ⟨a.1, v, h⟩
    · exact ⟨a.1, v, h⟩

theorem card_single {P : Pomset.{u} (Act Loc Val)} {e : P.E} (he : ∀ a, a = e)
    (R : P.E → Prop) [Decidable (R e)] : Nat.card {a : P.E // R a} = if R e then 1 else 0 := by
  split_ifs with h
  · have : Unique {a : P.E // R a} :=
      { default := ⟨e, h⟩, uniq := fun a => Subtype.ext (he a.1) }
    exact Nat.card_unique
  · have : IsEmpty {a : P.E // R a} := ⟨fun a => h (he a.1 ▸ a.2)⟩
    exact Nat.card_of_isEmpty

variable [DecidableEq Loc]

/-- The three buffer facts for one location. -/
def BufFacts (P : Pomset.{u} (Act Loc Val)) (s : Footstep Loc Val) (x : Loc) : Prop :=
  ((s.2 (.buf x)).isSome ↔ HasW P x) ∧ ((s.2 (.buf x)).isSome → (s.1 (.buf x)).isSome) ∧
    ∀ e e', s.1 (.buf x) = some e → s.2 (.buf x) = some e' →
      e.count + bufWriteCount P x = e'.count + writeCount P x

theorem env_left_buf {E : List (Loc × Val)} {a : Footstep Loc Val} (ha : a ∈ envFp E)
    (b : Footstep Loc Val) (x : Loc) :
    (a.seq b).1 (.buf x) = b.1 (.buf x) ∧ (a.seq b).2 (.buf x) = b.2 (.buf x) := by
  obtain ⟨h₁, h₂, -, -⟩ := (mem_envFp_iff E a).1 ha
  rw [seq_fst_apply, seq_snd_apply, h₁ x, h₂ x]
  exact ⟨by simp, by cases b.2 (.buf x) <;> rfl⟩

theorem env_right_buf {E : List (Loc × Val)} {a : Footstep Loc Val} (ha : a ∈ envFp E)
    (b : Footstep Loc Val) (x : Loc) :
    (b.seq a).1 (.buf x) = b.1 (.buf x) ∧ (b.seq a).2 (.buf x) = b.2 (.buf x) := by
  obtain ⟨h₁, h₂, -, -⟩ := (mem_envFp_iff E a).1 ha
  rw [seq_fst_apply, seq_snd_apply, h₁ x, h₂ x]
  exact ⟨by cases b.1 (.buf x) <;> simp, rfl⟩

theorem act_facts {P : Pomset.{u} (Act Loc Val)} {e : P.E} (he : ∀ a, a = e)
    {f : Footstep Loc Val} (hf : f ∈ (P.label e).footprint) (x : Loc) : BufFacts P f x := by
  classical
  have hw : HasW P x ↔ ∃ v, P.label e = .write x v ∨ P.label e = .bufWrite x v :=
    ⟨fun ⟨a, v, h⟩ => ⟨v, he a ▸ h⟩, fun ⟨v, h⟩ => ⟨e, v, h⟩⟩
  have cb : bufWriteCount P x = if ∃ v, P.label e = .bufWrite x v then 1 else 0 :=
    card_single he (fun a => ∃ v, P.label a = .bufWrite x v)
  have cw : writeCount P x = if ∃ v, P.label e = .write x v then 1 else 0 :=
    card_single he (fun a => ∃ v, P.label a = .write x v)
  unfold BufFacts
  generalize hl : P.label e = act at hf hw cb cw
  cases act with
  | read y v =>
    rcases hf with rfl | ⟨n, rfl⟩ <;>
      exact ⟨by simp [BState.empty, hw], by simp [BState.empty], by simp [BState.empty]⟩
  | skip =>
    obtain rfl := hf
    exact ⟨by simp [BState.empty, hw], by simp [BState.empty], by simp [BState.empty]⟩
  | bufWrite y v =>
    obtain ⟨v', n, rfl⟩ := hf
    by_cases hy : x = y
    · subst hy
      refine ⟨by simp [bf, hw], by simp [bf], ?_⟩
      intro e₁ e₂ h₁ h₂
      simp only [bf, ite_true, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      rw [cb, cw]
      cases n <;> simp [BEntry.mk, BEntry.count]
    · refine ⟨by simp [bf, hy, hw, Ne.symm hy], by simp [bf, hy], ?_⟩
      intro e₁ e₂ h₁; simp [bf, hy] at h₁
  | write y v =>
    obtain ⟨v', v'', n, rfl⟩ := hf
    by_cases hy : x = y
    · subst hy
      refine ⟨by simp [BState.union, gl, bf, hw], by simp [BState.union, gl, bf], ?_⟩
      intro e₁ e₂ h₁ h₂
      simp only [BState.union, gl, bf, ite_true, Option.some.injEq, Option.none_or] at h₁ h₂
      subst h₁ h₂
      rw [cb, cw]
      cases n <;> simp [BEntry.mk, BEntry.count]
    · refine ⟨by simp [BState.union, gl, bf, hy, hw, Ne.symm hy],
        by simp [BState.union, gl, bf, hy], ?_⟩
      intro e₁ e₂ h₁; simp [BState.union, gl, bf, hy] at h₁

theorem fp_buf_facts {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) : BufFacts P s x := by
  induction h with
  | act P e he L₁ L₂ s hs =>
    obtain ⟨_, ⟨a, ha, f, hf, -, rfl⟩, c, hc, -, rfl⟩ := hs
    obtain ⟨r₁, r₂⟩ := env_right_buf hc (a.seq f) x
    obtain ⟨l₁, l₂⟩ := env_left_buf ha f x
    have := act_facts he hf x
    unfold BufFacts at this ⊢
    rwa [r₁, r₂, l₁, l₂]
  | seq P D _ _ _ t₁ t₂ h₁ h₂ ok ih₁ ih₂ =>
    have : Finite P.E := fp_finite_events (FP.seq P D ‹_› _ _ t₁ t₂ h₁ h₂ ok)
    obtain ⟨d₁, s₁, c₁⟩ := ih₁
    obtain ⟨d₂, s₂, c₂⟩ := ih₂
    have okx := ok (.buf x)
    rw [BState.upd_apply] at okx
    unfold BufFacts at *
    rw [bufWriteCount_split D, writeCount_split D, seq_fst_apply, seq_snd_apply,
      hasW_split P D x]
    refine ⟨?_, ?_, ?_⟩
    · rw [← d₁, ← d₂]; cases t₂.2 (.buf x) <;> cases t₁.2 (.buf x) <;> simp
    · intro hs
      cases h₂' : t₂.2 (.buf x) with
      | some c =>
        have := s₂ (by simp [h₂'])
        cases h₁' : t₁.2 (.buf x) with
        | some _ =>
          have := s₁ (by simp [h₁'])
          cases h : t₁.1 (.buf x) <;> simp_all
        | none => cases h : t₁.1 (.buf x) <;> simp_all
      | none =>
        rw [h₂'] at hs
        have := s₁ (by simpa using hs)
        cases h : t₁.1 (.buf x) <;> simp_all
    · intro e e' he he'
      cases h₂' : t₂.2 (.buf x) with
      | some c₂' =>
        obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.1 (s₂ (by simp [h₂']))
        rw [h₂'] at he'
        simp only [Option.some_or, Option.some.injEq] at he'
        subst he'
        have i₂ := c₂ a₂ c₂' ha₂ h₂'
        cases h₁' : t₁.2 (.buf x) with
        | some c₁' =>
          obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.1 (s₁ (by simp [h₁']))
          have i₁ := c₁ a₁ c₁' ha₁ h₁'
          rw [ha₁] at he
          simp only [Option.some_or, Option.some.injEq] at he
          subst he
          have : c₁' = a₂ := okx c₁' a₂ (by simp [h₁']) ha₂
          subst this
          omega
        | none =>
          have z := counts_zero (P := P.induced D) (x := x) (fun hw => by
            have := d₁.2 hw; rw [h₁'] at this; simp at this)
          rw [h₁'] at he
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at he
          have hea : e = a₂ := by
            cases h : t₁.1 (.buf x) with
            | none => rw [h, ha₂] at he; simpa using he.symm
            | some a₁ =>
              rw [h] at he
              simp only [Option.some_or, Option.some.injEq] at he
              subst he
              exact okx a₁ a₂ (by simp [h₁', h]) ha₂
          subst hea
          omega
      | none =>
        rw [h₂'] at he'
        simp only [Option.none_or] at he'
        have z := counts_zero (P := P.induced fun e => ¬ D e) (x := x) (fun hw => by
          have := d₂.2 hw; rw [h₂'] at this; simp at this)
        obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.1 (s₁ (by simp [he']))
        rw [ha₁] at he
        simp only [Option.some_or, Option.some.injEq] at he
        subst he
        have := c₁ a₁ e' ha₁ he'
        omega
  | par P D _ _ t₁ t₂ h₁ h₂ z₁ z₁' z₂ z₂' _ _ ih₁ ih₂ =>
    have : Finite P.E := fp_finite_events (FP.par P D ‹_› _ t₁ t₂ h₁ h₂ z₁ z₁' z₂ z₂' ‹_› ‹_›)
    obtain ⟨d₁, s₁, c₁⟩ := ih₁
    obtain ⟨d₂, s₂, c₂⟩ := ih₂
    have bal : ∀ (Q : Pomset.{u} (Act Loc Val)) (t : Footstep Loc Val),
        BufFacts Q t x → Zeta t.1 → Zeta t.2 → bufWriteCount Q x = writeCount Q x := by
      intro Q t ⟨d, sb, c⟩ z z'
      cases ht : t.2 (.buf x) with
      | some c' =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (sb (by simp [ht]))
        have := c a c' ha ht
        rw [z x a ha, z' x c' ht] at this
        simpa [BEntry.count] using this
      | none =>
        have := counts_zero (P := Q) (x := x) (fun hw => by
          have := d.2 hw; rw [ht] at this; simp at this)
        rw [this.1, this.2]
    have b₁ := bal _ t₁ ⟨d₁, s₁, c₁⟩ z₁ z₁'
    have b₂ := bal _ t₂ ⟨d₂, s₂, c₂⟩ z₂ z₂'
    unfold BufFacts at *
    rw [bufWriteCount_split D, writeCount_split D, hasW_split P D x]
    refine ⟨?_, ?_, ?_⟩
    · change ((t₁.2 (.buf x)).or (t₂.2 (.buf x))).isSome ↔ _
      rw [← d₁, ← d₂]; cases t₁.2 (.buf x) <;> cases t₂.2 (.buf x) <;> simp
    · intro hs
      change ((t₁.2 (.buf x)).or (t₂.2 (.buf x))).isSome = true at hs
      change ((t₁.1 (.buf x)).or (t₂.1 (.buf x))).isSome = true
      cases h₁' : t₁.2 (.buf x) with
      | some _ =>
        have := s₁ (by simp [h₁']); cases h : t₁.1 (.buf x) <;> simp_all
      | none =>
        rw [h₁'] at hs
        have := s₂ (by simpa using hs); cases h : t₁.1 (.buf x) <;> simp_all
    · intro e e' he he'
      have ze : e = .zero := BState.zeta_union z₁ z₂ x e he
      have ze' : e' = .zero := BState.zeta_union z₁' z₂' x e' he'
      subst ze ze'
      simp only [BEntry.count]
      omega

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
