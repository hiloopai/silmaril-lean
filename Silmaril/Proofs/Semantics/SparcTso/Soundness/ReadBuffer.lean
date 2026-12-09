module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.ReadMemory
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Flushed

/-!
# Reads served from the buffer, and Lemma 4.3

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1, Lemma 4.3.

`read_buffer`, by induction on the derivation of `(σ,τ) ∈ ⟦P⟧_Λ` for an environment
`Λ` that respects `<_P` (`Mono`). Let `r = (x=v)` be a read whose buffer count for `x`
is positive:
* if `b` is the greatest buffer write to `x` below `r`, then `b = (x̄ := v)`;
* if there is no buffer write to `x` below `r`, then `σ(x̄) = v_{n+1}`.

The `Seq` case uses Prop. 3.11 (`FP.buf_count`), Prop. 3.15(3) (`FP.buf_dom`,
`FP.buf_sub`) and its value form (`FP.buf_last`).

Lemma 4.3 follows. With `r <_P ω(b)`, the count at `r` is positive. `JoinFlushed`
makes every buffer write to `x` below `r` comparable with `b`: an incomparable one
would put `ω(b)` below `r`. So a `<_P`-maximal `b` is the greatest one.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- The environment lists no event after one of its `<_P`-successors. -/
def Mono (P : Pomset.{u} (Act Loc Val)) (Λ : List (Slot P)) : Prop :=
  Λ.Pairwise fun s t => ∀ a b, s = .inl a → t = .inl b → ¬ P.lt b a

omit [DecidableEq Loc] in
theorem mono_of_gamma {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Gamma P Λ) :
    Mono P Λ := by
  rw [Mono, List.pairwise_iff_get]
  intro i j hij a b ha hb hba
  exact absurd (h.2 j i b a hb ha hba) (not_lt.2 hij.le)

omit [DecidableEq Loc] in
theorem mono_seq_left {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    {Λ₁ : List (Slot (P.induced D))} {Λ₂ : List (Slot P)} (h : Mono P (Λ₁.map (Slot.lift D) ++ Λ₂)) :
    Mono (P.induced D) Λ₁ := by
  have h1 := (List.pairwise_append.1 h).1
  rw [Mono, List.pairwise_map] at *
  refine h1.imp fun {s t} hst a b ha hb hba => ?_
  subst ha hb
  exact hst a.1 b.1 rfl rfl hba

omit [DecidableEq Loc] in
theorem mono_seq_right {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    {Λ₁ : List (Slot P)} {Λ₂ : List (Slot (P.induced D))} (h : Mono P (Λ₁ ++ Λ₂.map (Slot.lift D))) :
    Mono (P.induced D) Λ₂ := by
  have h2 := (List.pairwise_append.1 h).2.1
  rw [Mono, List.pairwise_map] at *
  refine h2.imp fun {s t} hst a b ha hb hba => ?_
  subst ha hb
  exact hst a.1 b.1 rfl rfl hba

omit [DecidableEq Loc] in
theorem mono_parProj {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) {Λ : List (Slot P)}
    (h : Mono P Λ) : Mono (P.induced D) (Λ.filterMap (Slot.parProj D)) := by
  classical
  refine List.Pairwise.filterMap _ ?_ h
  intro s t hst s' hs' t' ht' a b ha hb hba
  subst ha hb
  have hs : s = .inl a.1 := by
    revert hs'; unfold Slot.parProj
    rcases s with s | s
    · by_cases hD : D s
      · simp only [hD, dite_true, Option.some.injEq, Sum.inl.injEq]
        intro h; cases h; rfl
      · simp only [hD, dite_false]; split <;> simp
    · simp
  have ht : t = .inl b.1 := by
    revert ht'; unfold Slot.parProj
    rcases t with t | t
    · by_cases hD : D t
      · simp only [hD, dite_true, Option.some.injEq, Sum.inl.injEq]
        intro h; cases h; rfl
      · simp only [hD, dite_false]; split <;> simp
    · simp
  exact hst a.1 b.1 hs ht hba

/-- `b` is the greatest buffer write to `x` below `r`. -/
def Greatest (P : Pomset.{u} (Act Loc Val)) (r : P.E) (x : Loc) (b : P.E) : Prop :=
  ∀ b', (∃ v, P.label b' = .bufWrite x v) → P.lt b' r → b' = b ∨ P.lt b' b

theorem lastBufWrite_some_of_all {P : Pomset.{u} (Act Loc Val)} {L : List (Slot P)} {x : Loc}
    {u : Val} (h : ∀ t ∈ L, ∀ u', Slot.bufWriteVal x t = some u' → u' = u) :
    lastBufWrite L x = none ∨ lastBufWrite L x = some u := by
  unfold lastBufWrite
  cases hl : (L.filterMap (Slot.bufWriteVal x)).getLast? with
  | none => exact Or.inl rfl
  | some u' =>
    right
    have hm := List.mem_of_getLast? hl
    obtain ⟨t, ht, htu⟩ := List.mem_filterMap.1 hm
    rw [h t ht u' htu]

theorem bufWriteVal_inl {P : Pomset.{u} (Act Loc Val)} {b : P.E} {x : Loc} {v : Val}
    (h : P.label b = .bufWrite x v) : Slot.bufWriteVal x (.inl b : Slot P) = some v := by
  simp [Slot.bufWriteVal, h, Act.bufWriteVal]

theorem bufWriteVal_eq {P : Pomset.{u} (Act Loc Val)} {b : P.E} {x : Loc} {u : Val}
    (h : Slot.bufWriteVal x (.inl b : Slot P) = some u) : P.label b = .bufWrite x u := by
  revert h; simp only [Slot.bufWriteVal]
  cases P.label b <;> simp [Act.bufWriteVal]

/-- In an environment respecting `<_P`, the last buffer write to `x` is the greatest one,
if every buffer write to `x` lies at or below it. -/
theorem lastBufWrite_greatest {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (hm : Mono P Λ)
    {x : Loc} {b : P.E} {vb : Val} (hb : P.label b = .bufWrite x vb) (hmem : Sum.inl b ∈ Λ)
    (hall : ∀ b', (∃ v, P.label b' = .bufWrite x v) → b' = b ∨ P.lt b' b) :
    lastBufWrite Λ x = some vb := by
  obtain ⟨A', B', rfl⟩ := List.append_of_mem hmem
  have hB : ∀ t ∈ B', ∀ u', Slot.bufWriteVal x t = some u' → u' = vb := by
    intro t ht u' htu
    rcases t with b' | w
    · have hb' := bufWriteVal_eq htu
      rcases hall b' ⟨u', hb'⟩ with rfl | hlt
      · rw [hb] at hb'; cases hb'; rfl
      · exfalso
        have hp := (List.pairwise_append.1 hm).2.1
        rw [List.pairwise_cons] at hp
        exact hp.1 _ ht b b' rfl rfl hlt
    · simp [Slot.bufWriteVal] at htu
  rw [show A' ++ .inl b :: B' = A' ++ [.inl b] ++ B' by simp, lastBufWrite_append,
    lastBufWrite_append]
  have hs : lastBufWrite [(.inl b : Slot P)] x = some vb := by
    simp [lastBufWrite, bufWriteVal_inl hb]
  rw [hs]
  rcases lastBufWrite_some_of_all hB with h | h <;> rw [h] <;> rfl

/-- A read with a positive buffer count reads the greatest buffer write to `x` below it,
or the pending value of `σ(x̄)` if there is none. -/
theorem read_buffer {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) :
    ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v → Mono P Λ →
      ∀ e : BEntry Val, s.1 (.buf x) = some e →
      writeBelow P r x < e.count + bufBelow P r x →
      (∀ b, (∃ v₁, P.label b = .bufWrite x v₁) → P.lt b r → Greatest P r x b →
        P.label b = .bufWrite x v) ∧
      ((∀ b v₁, P.label b = .bufWrite x v₁ → ¬ P.lt b r) → ∃ n, e = .succ v n) := by
  induction h with
  | act P e₀ he L₁ L₂ s hs =>
    intro r x v hr _ e he' hcnt
    obtain rfl := he r
    have hnone : ∀ a, ¬ P.lt a r := fun a ha => by
      have h1 := he a; rw [h1] at ha; exact P.lt_irrefl _ ha
    refine ⟨fun b _ hbr => absurd hbr (hnone b), fun _ => ?_⟩
    obtain ⟨_, ⟨a, ha, f, hf, -, rfl⟩, b, hb, -, rfl⟩ := hs
    have ha1b := (envFp_no_buf ha x).1
    have ha2b := (envFp_no_buf ha x).2
    have hzero : bufBelow P r x = 0 := by
      unfold bufBelow; rw [Nat.card_eq_zero]; left; exact ⟨fun a => hnone a.1 a.2.1⟩
    rw [hzero, Nat.add_zero] at hcnt
    rw [hr] at hf
    rcases hf with rfl | ⟨n, rfl⟩
    · exfalso
      have : (((a.seq (union (gl x v) (bf x (BEntry.mk v 0)), BState.empty)).seq b).1
          (.buf x)) = some .zero := by
        simp [Footstep.seq, BState.union, BState.sdiff, ha1b, ha2b, bf, gl, BEntry.mk]
      rw [this] at he'; cases he'
      simp [BEntry.count] at hcnt
    · refine ⟨n, ?_⟩
      have : (((a.seq (bf x (BEntry.mk v (n + 1)), BState.empty)).seq b).1 (.buf x)) =
          some (BEntry.mk v (n + 1)) := by
        simp [Footstep.seq, BState.union, BState.sdiff, ha1b, ha2b, bf]
      rw [this] at he'; cases he'; rfl
  | seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok ih₁ ih₂ =>
    intro r x v hr hmono e he hcnt
    have hfin : Finite P.E := (FP.seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok).finite_events
    by_cases hDr : D r
    · -- `r` lies in the first part.
      have hbelow : ∀ a, P.lt a r → D a := fun a ha => by
        by_contra hna
        exact P.lt_irrefl _ (P.lt_trans ha (hD r a hDr hna))
      obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.1 (buf_init_of_read h₁ ⟨r, hDr⟩ x v hr)
      have hee : e₁ = e := by
        have : (s₁.seq s₂).1 (.buf x) = some e₁ := by simp [Footstep.seq, BState.union, he₁]
        rw [this] at he; exact Option.some.inj he
      subst hee
      have hb := card_below_induced D hDr hbelow (fun a => ∃ v, a = .bufWrite x v)
      have hw := card_below_induced D hDr hbelow (fun a => ∃ v, a = .write x v)
      obtain ⟨i1, i2⟩ := ih₁ ⟨r, hDr⟩ x v hr (mono_seq_left D hmono) e₁ he₁ (by
        unfold bufBelow writeBelow at hcnt ⊢; rw [← hb, ← hw]; exact hcnt)
      refine ⟨fun b hbw hbr hg => i1 ⟨b, hbelow b hbr⟩ hbw hbr fun b' hb' hb'r => ?_,
        fun hno => i2 fun b v₁ hl hlt => hno b.1 v₁ hl hlt⟩
      rcases hg b'.1 hb' hb'r with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    · -- `r` lies in the second part; the first part is below `r`.
      have habove : ∀ a, D a → P.lt a r := fun a ha => hD a r ha hDr
      obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.1 (buf_init_of_read h₂ ⟨r, hDr⟩ x v hr)
      have hrel : e.count + bufWriteCount (P.induced D) x =
          e₂.count + writeCount (P.induced D) x := by
        cases ht : s₁.2 (.buf x) with
        | some t =>
          obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.1 (FP.buf_sub h₁ x (by simp [ht]))
          have h1 : e₁ = e := by
            have : (s₁.seq s₂).1 (.buf x) = some e₁ := by
              simp [Footstep.seq, BState.union, he₁]
            rw [this] at he; exact Option.some.inj he
          have h2 : t = e₂ := ok (.buf x) t e₂ (by rw [BState.upd_apply, ht]; rfl) he₂
          subst h1 h2
          exact FP.buf_count h₁ x he₁ ht
        | none =>
          have hno := (FP.buf_dom h₁ x).not.1 (by simp [ht])
          have hB : bufWriteCount (P.induced D) x = 0 := by
            unfold bufWriteCount; rw [Nat.card_eq_zero]; left
            exact ⟨fun a => let ⟨v', hv⟩ := a.2; hno ⟨a.1, v', Or.inr hv⟩⟩
          have hG : writeCount (P.induced D) x = 0 := by
            unfold writeCount; rw [Nat.card_eq_zero]; left
            exact ⟨fun a => let ⟨v', hv⟩ := a.2; hno ⟨a.1, v', Or.inl hv⟩⟩
          rw [hB, hG]
          cases h1 : s₁.1 (.buf x) with
          | some e₁ =>
            have h1' : e₁ = e := by
              have : (s₁.seq s₂).1 (.buf x) = some e₁ := by
                simp [Footstep.seq, BState.union, h1]
              rw [this] at he; exact Option.some.inj he
            have := ok (.buf x) e₁ e₂ (by rw [BState.upd_apply, ht, h1]; rfl) he₂
            rw [← h1', this]
          | none =>
            have : (s₁.seq s₂).1 (.buf x) = some e₂ := by
              simp [Footstep.seq, BState.union, BState.sdiff, h1, ht, he₂]
            rw [this] at he; rw [Option.some.inj he]
      have hb := card_below_split D hDr habove (fun a => ∃ v, a = .bufWrite x v)
      have hw := card_below_split D hDr habove (fun a => ∃ v, a = .write x v)
      obtain ⟨i1, i2⟩ := ih₂ ⟨r, hDr⟩ x v hr (mono_seq_right (fun e => ¬ D e) hmono) e₂ he₂ (by
        unfold bufBelow writeBelow at hcnt ⊢
        rw [hb, hw] at hcnt
        unfold bufWriteCount writeCount at hrel
        omega)
      -- The value of `σ₂(x̄)` when no buffer write of the second part is below `r`.
      have hval : (∀ b : (P.induced fun e => ¬ D e).E, ∀ v₁,
          (P.induced fun e => ¬ D e).label b = .bufWrite x v₁ →
          ¬ (P.induced fun e => ¬ D e).lt b ⟨r, hDr⟩) →
          lastBufWrite Λ₁ x = some v ∨
            (lastBufWrite Λ₁ x = none ∧ ∃ m, e = .succ v m) := by
        intro hno₂
        obtain ⟨n₂, hn₂⟩ := i2 hno₂
        subst hn₂
        cases ht : s₁.2 (.buf x) with
        | some t =>
          have h2 : t = .succ v n₂ := ok (.buf x) t _ (by rw [BState.upd_apply, ht]; rfl) he₂
          subst h2
          rcases FP.buf_last h₁ x ht with h | ⟨h, m, hm⟩
          · exact Or.inl h
          · refine Or.inr ⟨h, m, ?_⟩
            have : (s₁.seq s₂).1 (.buf x) = some (.succ v m) := by
              simp [Footstep.seq, BState.union, hm]
            rw [this] at he; exact (Option.some.inj he).symm
        | none =>
          have hno := (FP.buf_dom h₁ x).not.1 (by simp [ht])
          refine Or.inr ⟨lastBufWrite_eq_none Λ₁ x fun a v' h' => hno ⟨a, v', Or.inr h'⟩,
            n₂, ?_⟩
          cases h1 : s₁.1 (.buf x) with
          | some e₁ =>
            have h1' : e₁ = e := by
              have : (s₁.seq s₂).1 (.buf x) = some e₁ := by
                simp [Footstep.seq, BState.union, h1]
              rw [this] at he; exact Option.some.inj he
            have := ok (.buf x) e₁ _ (by rw [BState.upd_apply, ht, h1]; rfl) he₂
            rw [← h1', this]
          | none =>
            have : (s₁.seq s₂).1 (.buf x) = some (.succ v n₂) := by
              simp [Footstep.seq, BState.union, BState.sdiff, h1, ht, he₂]
            rw [this] at he; exact (Option.some.inj he).symm
      constructor
      · intro b hbw hbr hg
        by_cases hDb : D b
        · -- `b` lies in the first part, so nothing of the second part is below `r`.
          have hno₂ : ∀ b' : (P.induced fun e => ¬ D e).E, ∀ v₁,
              (P.induced fun e => ¬ D e).label b' = .bufWrite x v₁ →
              ¬ (P.induced fun e => ¬ D e).lt b' ⟨r, hDr⟩ := by
            intro b' v₁ hl hlt
            rcases hg b'.1 ⟨v₁, hl⟩ hlt with h | h
            · exact b'.2 (h ▸ hDb)
            · exact P.lt_irrefl _ (P.lt_trans h (hD b b'.1 hDb b'.2))
          obtain ⟨vb, hvb⟩ := hbw
          have hlast : lastBufWrite Λ₁ x = some vb := by
            refine lastBufWrite_greatest (mono_seq_left D hmono) (b := ⟨b, hDb⟩) hvb
              (FP.mem h₁ ⟨b, hDb⟩) fun b' hb' => ?_
            rcases hg b'.1 hb' (habove _ b'.2) with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr h
          rcases hval hno₂ with h | ⟨h, -⟩ <;> rw [hlast] at h
          · cases h; exact hvb
          · cases h
        · exact i1 ⟨b, hDb⟩ hbw hbr fun b' hb' hb'r => by
            rcases hg b'.1 hb' hb'r with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr h
      · intro hno
        rcases hval (fun b v₁ hl hlt => hno b.1 v₁ hl hlt) with h | ⟨-, m, hm⟩
        · exfalso
          have := lastBufWrite_eq_none Λ₁ x fun a v' h' => hno a.1 v' h' (habove _ a.2)
          rw [this] at h; cases h
        · exact ⟨m, hm⟩
  | par P D hD Λ s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro r x v hr hmono e he hcnt
    change union s₁.1 s₂.1 (.buf x) = some e at he
    have hez : e = .zero := BState.zeta_union z₁ z₂ x e he
    by_cases hDr : D r
    · have hbelow : ∀ a, P.lt a r → D a := fun a ha => by
        by_contra hna; exact (hD r a hDr hna).2 ha
      obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.1 (buf_init_of_read h₁ ⟨r, hDr⟩ x v hr)
      have hee : e₁ = e := by rw [hez, z₁ x e₁ he₁]
      subst hee
      have hb := card_below_induced D hDr hbelow (fun a => ∃ v, a = .bufWrite x v)
      have hw := card_below_induced D hDr hbelow (fun a => ∃ v, a = .write x v)
      obtain ⟨i1, i2⟩ := ih₁ ⟨r, hDr⟩ x v hr (mono_parProj D hmono) e₁ he₁ (by
        unfold bufBelow writeBelow at hcnt ⊢; rw [← hb, ← hw]; exact hcnt)
      refine ⟨fun b hbw hbr hg => i1 ⟨b, hbelow b hbr⟩ hbw hbr fun b' hb' hb'r => ?_,
        fun hno => i2 fun b v₁ hl hlt => hno b.1 v₁ hl hlt⟩
      rcases hg b'.1 hb' hb'r with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    · have hbelow : ∀ a, P.lt a r → ¬ D a := fun a ha hDa => (hD a r hDa hDr).1 ha
      obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.1 (buf_init_of_read h₂ ⟨r, hDr⟩ x v hr)
      have hee : e₂ = e := by rw [hez, z₂ x e₂ he₂]
      subst hee
      have hb := card_below_induced (fun e => ¬ D e) hDr hbelow (fun a => ∃ v, a = .bufWrite x v)
      have hw := card_below_induced (fun e => ¬ D e) hDr hbelow (fun a => ∃ v, a = .write x v)
      obtain ⟨i1, i2⟩ := ih₂ ⟨r, hDr⟩ x v hr (mono_parProj _ hmono) e₂ he₂ (by
        unfold bufBelow writeBelow at hcnt ⊢; rw [← hb, ← hw]; exact hcnt)
      refine ⟨fun b hbw hbr hg => i1 ⟨b, hbelow b hbr⟩ hbw hbr fun b' hb' hb'r => ?_,
        fun hno => i2 fun b v₁ hl hlt => hno b.1 v₁ hl hlt⟩
      rcases hg b'.1 hb' hb'r with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h

end Silmaril.Proofs.Semantics.SparcTso.Soundness

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState Footstep

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-! ## Lemma 4.3 -/

omit [DecidableEq Loc] in
/-- With `r <_P ω(b)`, `ω⁻¹` injects the global writes to `x` below `r` into the buffer
writes to `x` below `r` other than `b`. -/
theorem writeBelow_lt_bufBelow {P : TPomset Loc Val} [Finite P.E] (ω : Balancing P) {r : P.E}
    {x : Loc} {b : P.E} {v' : Val} (hb : P.label b = .bufWrite x v') (hbr : P.lt b r)
    (hrω : P.lt r (ω.img b)) : writeBelow P r x < bufBelow P r x := by
  classical
  have pre : ∀ g : {a : P.E // P.lt a r ∧ ∃ v, P.label a = .write x v},
      ∃ c : {a : P.E // P.lt a r ∧ ∃ v, P.label a = .bufWrite x v}, ω.img c.1 = g.1 := by
    intro g
    obtain ⟨u, hu⟩ := g.2.2
    obtain ⟨c, hc, hcg⟩ := Img.exists_img ω (show (P.label g.1).IsWrite by rw [hu]; trivial)
    have hcl : P.label c = .bufWrite x u := by
      have := Img.label_img ω hc
      rw [hcg, hu] at this
      revert this hc; cases P.label c <;> simp [Act.unbuffer, Act.IsBufWrite]
      intro h₁ h₂; exact ⟨h₁.symm, h₂.symm⟩
    exact ⟨⟨c, P.lt_trans (hcg ▸ Img.lt_img ω hc) g.2.1, u, hcl⟩, hcg⟩
  let f := fun g => (pre g).choose
  have hf : ∀ g, ω.img (f g).1 = g.1 := fun g => (pre g).choose_spec
  have hinj : Function.Injective f := fun g g' h => Subtype.ext (by
    rw [← hf g, ← hf g', h])
  have hnot : (⟨b, hbr, v', hb⟩ : {a : P.E // P.lt a r ∧ ∃ v, P.label a = .bufWrite x v}) ∉
      Set.range f := by
    rintro ⟨g, hg⟩
    have := hf g
    rw [hg] at this
    exact P.lt_irrefl _ (P.lt_trans hrω (this ▸ g.2.1))
  unfold writeBelow bufBelow
  have := Fintype.ofFinite {a : P.E // P.lt a r ∧ ∃ v, P.label a = .write x v}
  have := Fintype.ofFinite {a : P.E // P.lt a r ∧ ∃ v, P.label a = .bufWrite x v}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hinj hnot

/-- Lemma 4.3, for a `ω` that flushes before joins, holds for the footprints of §3.4. -/
theorem lemma43_holds : Task.lemma43 Loc Val := by
  intro P ω Λ hΛ s hs z₁ _ hJ r x v hr b v' hb hbr hmax hrω
  have := hs.finite_events
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (buf_init_of_read hs r x v hr)
  have hez : e = .zero := z₁ x e he
  have hcnt : writeBelow P r x < e.count + bufBelow P r x := by
    rw [hez]; simpa [BEntry.count] using writeBelow_lt_bufBelow ω hb hbr hrω
  have hg : Greatest P r x b := by
    intro b' ⟨u, hu⟩ hb'r
    by_contra hne
    push Not at hne
    have hinc : P.Incomparable b b' := by
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact hne.1 h.symm
        · exact hmax b' u hu hb'r h
      · rintro (h | h)
        · exact hne.1 h
        · exact hne.2 h
    have := hJ b b' r (isBufWrite_of_eq hb)
      (by rw [hu]; simp [Act.IsWrite]) (by rw [hr]; simp [Act.IsWrite]) hbr hb'r hinc
    exact P.lt_irrefl _ (P.lt_trans hrω this)
  have := (read_buffer hs r x v hr (mono_of_gamma hΛ) e he hcnt).1 b ⟨v', hb⟩ hbr hg
  rw [hb] at this
  cases this; rfl

end Silmaril.Proofs.Semantics.SparcTso.Soundness
