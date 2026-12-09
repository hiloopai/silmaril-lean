module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.ReadInitial
public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Value

/-!
# Reads served from memory, and Lemma 4.2

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1, Lemma 4.2.

`read_memory`, by induction on the derivation of `(σ,τ) ∈ ⟦P⟧_Λ`: let `r = (x=v)` be a
read, and suppose the buffer count for `x` at `r` is zero, that is,
`σ[x̄] + #{b <_P r | b = x̄:=_} = #{g <_P r | g = x:=_}`. Then `r` reads the last
global write to `x` before it in `Λ`, or `σ(x)` if there is none. The `Seq` case
composes Prop. 3.11 (`FP.buf_count`) and Prop. 3.15(3) (`FP.buf_dom`, `FP.buf_sub`)
over the part of the derivation before `r`, and Cor. 3.16 (`FP.final_glob`) for
memory.

Lemma 4.2 follows. When every buffer write to `x` below `r` is flushed below `r`,
`ω` matches the buffer writes to `x` below `r` with the global writes to `x` below
`r`, so the count at `r` is `σ[x̄] = 0`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- Buffer writes to `x` strictly below `r`. -/
noncomputable def bufBelow (P : Pomset.{u} (Act Loc Val)) (r : P.E) (x : Loc) : ℕ :=
  Nat.card {a : P.E // P.lt a r ∧ ∃ v, P.label a = .bufWrite x v}

/-- Global writes to `x` strictly below `r`. -/
noncomputable def writeBelow (P : Pomset.{u} (Act Loc Val)) (r : P.E) (x : Loc) : ℕ :=
  Nat.card {a : P.E // P.lt a r ∧ ∃ v, P.label a = .write x v}

/-! ## Counting below a read -/

omit [DecidableEq Loc] in
/-- If everything below `r` lies in `D`, counting below `r` in `P` and in `P↾D` agree. -/
theorem card_below_induced {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) {r : P.E} (hr : D r)
    (hbelow : ∀ a, P.lt a r → D a) (φ : Act Loc Val → Prop) :
    Nat.card {a : P.E // P.lt a r ∧ φ (P.label a)} =
      Nat.card {a : (P.induced D).E // (P.induced D).lt a ⟨r, hr⟩ ∧ φ ((P.induced D).label a)} :=
  Nat.card_congr
    { toFun := fun a => ⟨⟨a.1, hbelow _ a.2.1⟩, a.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [DecidableEq Loc] in
/-- If all of `P↾D` lies below `r ∉ D`, counting below `r` splits over `D`. -/
theorem card_below_split {P : Pomset.{u} (Act Loc Val)} [Finite P.E] (D : P.E → Prop) {r : P.E}
    (hr : ¬ D r) (habove : ∀ a, D a → P.lt a r) (φ : Act Loc Val → Prop) :
    Nat.card {a : P.E // P.lt a r ∧ φ (P.label a)} =
      Nat.card {a : (P.induced D).E // φ ((P.induced D).label a)} +
      Nat.card {a : (P.induced fun e => ¬ D e).E //
        (P.induced fun e => ¬ D e).lt a ⟨r, hr⟩ ∧ φ ((P.induced fun e => ¬ D e).label a)} := by
  classical
  have : Finite (P.induced D).E := Finite.of_injective Subtype.val Subtype.val_injective
  have : Finite (P.induced fun e => ¬ D e).E :=
    Finite.of_injective Subtype.val Subtype.val_injective
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun a => if h : D a.1 then .inl ⟨⟨a.1, h⟩, a.2.2⟩ else .inr ⟨⟨a.1, h⟩, a.2⟩
      invFun := fun s => match s with
        | .inl a => ⟨a.1.1, habove _ a.1.2, a.2⟩
        | .inr a => ⟨a.1.1, a.2⟩
      left_inv := fun a => by by_cases h : D a.1 <;> simp [h]
      right_inv := by
        rintro (⟨⟨a, ha⟩, h⟩ | ⟨⟨a, ha⟩, h⟩) <;> simp [ha] }

/-! ## The initial buffer of a read -/

/-- A pomset that reads `x` requires `x̄` in its initial state. -/
theorem buf_init_of_read {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : ∀ (r : P.E) (x : Loc) (v : Val), P.label r = .read x v →
      (s.1 (.buf x)).isSome := by
  induction h with
  | act P e he L₁ L₂ s hs =>
    intro r x v hr
    obtain rfl := he r
    obtain ⟨_, ⟨a, ha, f, hf, -, rfl⟩, b, hb, -, rfl⟩ := hs
    rw [hr] at hf
    have h1 := (envFp_no_buf ha x).1
    have h2 := (envFp_no_buf ha x).2
    rcases hf with rfl | ⟨n, rfl⟩ <;>
      simp [Footstep.seq, BState.union, BState.sdiff, h1, h2, bf]
  | seq P D _ Λ₁ Λ₂ s₁ s₂ h₁ _ _ ih₁ ih₂ =>
    intro r x v hr
    by_cases hDr : D r
    · have := ih₁ ⟨r, hDr⟩ x v hr
      simp only [Footstep.seq, BState.union]
      cases h1 : s₁.1 (.buf x) <;> simp_all
    · have h2 := ih₂ ⟨r, hDr⟩ x v hr
      simp only [Footstep.seq, BState.union, BState.sdiff]
      cases h1 : s₁.1 (.buf x) with
      | some _ => rfl
      | none =>
        cases ht : s₁.2 (.buf x) with
        | none => simpa using h2
        | some _ =>
          have := FP.buf_sub h₁ x (by simp [ht])
          simp [h1] at this
  | par P D _ Λ s₁ s₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro r x v hr
    change ((s₁.1 (.buf x)).or (s₂.1 (.buf x))).isSome
    by_cases hDr : D r
    · have := ih₁ ⟨r, hDr⟩ x v hr
      cases h1 : s₁.1 (.buf x) <;> simp_all
    · have := ih₂ ⟨r, hDr⟩ x v hr
      cases s₁.1 (.buf x) <;> simp_all

/-! ## Reads served from memory -/

omit [DecidableEq Loc] in
theorem count_eq_zero {e : BEntry Val} (h : e.count = 0) : e = .zero := by
  cases e with
  | zero => rfl
  | succ _ n => simp [BEntry.count] at h

theorem lastWrite_isSome {L : List (Loc × Val)} {x : Loc} {u : Val} (h : (x, u) ∈ L) :
    (lastWrite L x).isSome := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    obtain ⟨y, w⟩ := a
    simp only [lastWrite]
    rcases List.mem_cons.1 h with h | h
    · cases h; cases lastWrite L x <;> simp
    · have := ih h; cases h' : lastWrite L x <;> simp_all

omit [DecidableEq Loc] in
theorem globalWrites_map_inr' {P : Pomset.{u} (Act Loc Val)} (L : List (Loc × Val)) :
    globalWrites (L.map (Sum.inr : Loc × Val → Slot P)) = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, globalWrites, List.filterMap_cons] at ih ⊢
    rw [ih]; rfl

/-- A read whose buffer count at `x` is zero reads the last global write to `x`
before it in `Λ`, or `σ(x)`. -/
theorem read_memory {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) :
    ∀ (r : P.E) (x : Loc) (v : Val) (A B : List (Slot P)), P.label r = .read x v →
      Λ = A ++ .inl r :: B → ∀ e : BEntry Val, s.1 (.buf x) = some e →
      e.count + bufBelow P r x = writeBelow P r x →
      (lastWrite (globalWrites A) x).or (s.1 (.glob x)) = some v := by
  induction h with
  | act P e₀ he L₁ L₂ s hs =>
    intro r x v A B hr hΛ e he' hcnt
    obtain rfl := he r
    have hAL : A = L₁.map Sum.inr := by
      rcases List.append_eq_append_iff.1 hΛ.symm with ⟨a', h₁, h₂⟩ | ⟨c', h₁, h₂⟩
      · cases a' with
        | nil => exact (by simpa using h₁.symm)
        | cons c a'' =>
          simp only [List.cons_append, List.cons.injEq] at h₂
          have : (Sum.inl r : Slot P) ∈ L₁.map Sum.inr := by rw [h₁, ← h₂.1]; simp
          simp at this
      · cases c' with
        | nil => exact (by simpa using h₁)
        | cons c c'' =>
          simp only [List.cons_append, List.cons.injEq] at h₂
          have : (Sum.inl r : Slot P) ∈ L₂.map Sum.inr := by rw [h₂.2]; simp
          simp at this
    subst hAL
    have hgw : globalWrites (L₁.map (Sum.inr : Loc × Val → Slot P)) = L₁ := by
      exact globalWrites_map_inr' L₁
    have hnone : ∀ a, ¬ P.lt a r := fun a ha => by
      have h1 := he a; rw [h1] at ha; exact P.lt_irrefl _ ha
    have hzero : bufBelow P r x = 0 := by
      unfold bufBelow; rw [Nat.card_eq_zero]; left
      exact ⟨fun a => hnone a.1 a.2.1⟩
    have hzero' : writeBelow P r x = 0 := by
      unfold writeBelow; rw [Nat.card_eq_zero]; left
      exact ⟨fun a => hnone a.1 a.2.1⟩
    rw [hzero, hzero', Nat.add_zero] at hcnt
    obtain ⟨_, ⟨a, ha, f, hf, okf, rfl⟩, b, hb, -, rfl⟩ := hs
    rw [hgw]
    have ha1b := (envFp_no_buf ha x).1
    have ha2b := (envFp_no_buf ha x).2
    have ha2 : a.2 (.glob x) = lastWrite L₁ x := ((mem_envFp_iff _ _).1 ha).2.2.2 x
    rw [hr] at hf
    rcases hf with rfl | ⟨n, rfl⟩
    · cases hl : lastWrite L₁ x with
      | some u =>
        have := okf (.glob x) u v (by rw [BState.upd_apply, ha2, hl]; rfl)
          (by simp [BState.union, gl])
        simp [this]
      | none =>
        have ha1 : a.1 (.glob x) = none := by
          cases h' : a.1 (.glob x) with
          | none => rfl
          | some _ =>
            obtain ⟨u, hu⟩ := (envFp_dom_iff ha x).1 (by simp [h'])
            have := lastWrite_isSome hu
            rw [hl] at this; simp at this
        simp [Footstep.seq, BState.union, BState.sdiff, ha1, ha2, hl, gl]
    · exfalso
      have hb' : (((a.seq (bf x (BEntry.mk v (n + 1)), BState.empty)).seq b).1 (.buf x)) =
          some (BEntry.mk v (n + 1)) := by
        simp [Footstep.seq, BState.union, BState.sdiff, ha1b, ha2b, bf]
      rw [hb'] at he'
      cases he'
      simp [BEntry.mk, BEntry.count] at hcnt
  | seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok ih₁ ih₂ =>
    intro r x v A B hr hΛ e he hcnt
    have hfin : Finite P.E := (FP.seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok).finite_events
    have key : (∃ a'', Λ₁.map (Slot.lift D) = A ++ .inl r :: a'') ∨
        ∃ c', A = Λ₁.map (Slot.lift D) ++ c' ∧
          Λ₂.map (Slot.lift fun e => ¬ D e) = c' ++ .inl r :: B := by
      rcases List.append_eq_append_iff.1 hΛ with ⟨a', h₁', h₂'⟩ | ⟨c', h₁', h₂'⟩
      · exact Or.inr ⟨a', h₁', h₂'⟩
      · cases c' with
        | nil => exact Or.inr ⟨[], by simpa using h₁'.symm, by simpa using h₂'.symm⟩
        | cons c c'' =>
          simp only [List.cons_append, List.cons.injEq] at h₂'
          obtain ⟨rfl, -⟩ := h₂'
          exact Or.inl ⟨c'', h₁'⟩
    rcases key with ⟨a'', h₁'⟩ | ⟨c', hAc, h₂'⟩
    · -- `r` lies in the first part.
      obtain ⟨hDr, A₁, B₁, rfl, hA₁⟩ := split_map_lift D h₁'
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
      have ih := ih₁ ⟨r, hDr⟩ x v A₁ B₁ hr rfl e₁ he₁ (by
        unfold bufBelow writeBelow at hcnt ⊢; rw [← hb, ← hw]; exact hcnt)
      rw [← hA₁, globalWrites_map_lift']
      cases hl : lastWrite (globalWrites A₁) x with
      | some u => rw [hl] at ih; exact ih
      | none =>
        rw [hl] at ih
        simp only [Option.none_or] at ih ⊢
        simp [Footstep.seq, BState.union, ih]
    · -- `r` lies in the second part; the first part is below `r`.
      obtain ⟨hDr, C₂, B₂, rfl, hC₂⟩ := split_map_lift (fun e => ¬ D e) h₂'
      have habove : ∀ a, D a → P.lt a r := fun a ha => hD a r ha hDr
      obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.1 (buf_init_of_read h₂ ⟨r, hDr⟩ x v hr)
      -- Prop. 3.11 across the first part.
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
      have ih := ih₂ ⟨r, hDr⟩ x v C₂ B₂ hr rfl e₂ he₂ (by
        unfold bufBelow writeBelow at hcnt ⊢
        rw [hb, hw] at hcnt
        unfold bufWriteCount writeCount at hrel
        omega)
      rw [hAc, globalWrites_append, ← hC₂, globalWrites_map_lift' (fun e => ¬ D e),
        globalWrites_map_lift', lastWrite_append]
      have hτg : s₁.2 (.glob x) = lastWrite (globalWrites Λ₁) x := FP.final_glob h₁ x
      cases hl₂ : lastWrite (globalWrites C₂) x with
      | some u => rw [hl₂] at ih; simpa using ih
      | none =>
        rw [hl₂, Option.none_or] at ih
        rw [Option.none_or]
        cases hl₁ : lastWrite (globalWrites Λ₁) x with
        | some u =>
          have := ok (.glob x) u v (by rw [BState.upd_apply, hτg, hl₁]; rfl) ih
          simp [this]
        | none =>
          rw [hl₁] at hτg
          rw [Option.none_or]
          cases h1 : s₁.1 (.glob x) with
          | some u =>
            have := ok (.glob x) u v (by rw [BState.upd_apply, hτg, h1]; rfl) ih
            simp [Footstep.seq, BState.union, h1, this]
          | none => simp [Footstep.seq, BState.union, BState.sdiff, h1, hτg, ih]
  | par P D hD Λ s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro r x v A B hr hΛ e he hcnt
    change union s₁.1 s₂.1 (.buf x) = some e at he
    by_cases hDr : D r
    · have hbelow : ∀ a, P.lt a r → D a := fun a ha => by
        by_contra hna; exact (hD r a hDr hna).2 ha
      obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.1 (buf_init_of_read h₁ ⟨r, hDr⟩ x v hr)
      have hee : e₁ = e := by
        have : (union s₁.1 s₂.1) (.buf x) = some e₁ := by simp [BState.union, he₁]
        rw [this] at he; exact Option.some.inj he
      subst hee
      have hb := card_below_induced D hDr hbelow (fun a => ∃ v, a = .bufWrite x v)
      have hw := card_below_induced D hDr hbelow (fun a => ∃ v, a = .write x v)
      have ih := ih₁ ⟨r, hDr⟩ x v (A.filterMap (Slot.parProj D)) (B.filterMap (Slot.parProj D)) hr
        (by rw [hΛ]; simp [List.filterMap_append, Slot.parProj, hDr]) e₁ he₁ (by
          unfold bufBelow writeBelow at hcnt ⊢; rw [← hb, ← hw]; exact hcnt)
      rw [globalWrites_parProj] at ih
      cases hl : lastWrite (globalWrites A) x with
      | some u => rw [hl] at ih; exact ih
      | none =>
        rw [hl, Option.none_or] at ih
        rw [Option.none_or]
        change (s₁.1 (.glob x)).or (s₂.1 (.glob x)) = some v
        rw [ih]; rfl
    · have hbelow : ∀ a, P.lt a r → ¬ D a := fun a ha hDa => (hD a r hDa hDr).1 ha
      obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.1 (buf_init_of_read h₂ ⟨r, hDr⟩ x v hr)
      have hee : e₂ = e := by
        rw [z₂ x e₂ he₂, BState.zeta_union z₁ z₂ x e he]
      subst hee
      have hb := card_below_induced (fun e => ¬ D e) hDr hbelow (fun a => ∃ v, a = .bufWrite x v)
      have hw := card_below_induced (fun e => ¬ D e) hDr hbelow (fun a => ∃ v, a = .write x v)
      have ih := ih₂ ⟨r, hDr⟩ x v (A.filterMap (Slot.parProj fun e => ¬ D e))
        (B.filterMap (Slot.parProj fun e => ¬ D e)) hr
        (by rw [hΛ]; simp [List.filterMap_append, Slot.parProj, hDr]) e₂ he₂ (by
          unfold bufBelow writeBelow at hcnt ⊢; rw [← hb, ← hw]; exact hcnt)
      rw [globalWrites_parProj] at ih
      cases hl : lastWrite (globalWrites A) x with
      | some u => rw [hl] at ih; exact ih
      | none =>
        rw [hl, Option.none_or] at ih
        rw [Option.none_or]
        change (s₁.1 (.glob x)).or (s₂.1 (.glob x)) = some v
        cases h1 : s₁.1 (.glob x) with
        | some u => rw [c (.glob x) u v h1 ih]; rfl
        | none => rw [ih]; rfl

end Silmaril.Proofs.Semantics.SparcTso.Soundness

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-! ## Lemma 4.2 -/

theorem lastWrite_single (x : Loc) (v : Val) : lastWrite [(x, v)] x = some v := by
  simp [lastWrite]

omit [DecidableEq Loc] in
theorem isWriteTo_of_globalWrite {P : Pomset.{u} (Act Loc Val)} {a : Slot P} {w : Loc × Val}
    (h : a.globalWrite = some w) : a.label.IsWriteTo w.1 := by
  revert h; unfold Slot.globalWrite
  cases a.label <;> simp [Act.IsWriteTo]
  intro h; subst h; rfl

/-- The last global write to `x` among the first `p` entries of `Λ`. -/
theorem lastWrite_take {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P)) (p : ℕ) (x : Loc)
    (i : Fin Λ.length) (v' : Val) (hi : i.val < p) (hiw : (Λ.get i).label = .write x v')
    (hmax : ∀ j : Fin Λ.length, j.val < p → (Λ.get j).label.IsWriteTo x → j ≤ i) :
    lastWrite (globalWrites (Λ.take p)) x = some v' := by
  have hsplit : Λ.take p = Λ.take i.val ++ Λ.get i :: (Λ.take p).drop (i.val + 1) := by
    have hlen : i.val < (Λ.take p).length := by simp; omega
    conv_lhs => rw [← List.take_append_drop i.val (Λ.take p)]
    rw [List.drop_eq_getElem_cons hlen, List.take_take, Nat.min_eq_left (by omega),
      List.getElem_take]
    rfl
  have hrest : ∀ w ∈ globalWrites ((Λ.take p).drop (i.val + 1)), w.1 ≠ x := by
    intro w hw hwx
    obtain ⟨a, ha, hga⟩ := List.mem_filterMap.1 hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_drop, List.length_take] at hk
    rw [List.getElem_drop, List.getElem_take] at hga
    have hkΛ : i.val + 1 + k < Λ.length := by omega
    have hkp : i.val + 1 + k < p := by omega
    have := hmax ⟨i.val + 1 + k, hkΛ⟩ hkp (by
      have := isWriteTo_of_globalWrite hga
      rw [hwx] at this
      exact this)
    simp [Fin.le_def] at this
    omega
  rw [hsplit, globalWrites_append]
  have hg : globalWrites [Λ.get i] = [(x, v')] := by
    simp only [globalWrites, List.filterMap_cons, List.filterMap_nil, Slot.globalWrite, hiw]
  rw [show Λ.get i :: (Λ.take p).drop (i.val + 1) =
      [Λ.get i] ++ (Λ.take p).drop (i.val + 1) from rfl, globalWrites_append, hg,
    lastWrite_append, lastWrite_append, lastWrite_none hrest, lastWrite_single]
  rfl

omit [DecidableEq Loc] in
/-- `ω` matches the buffer writes to `x` below `r` with the global writes to `x` below `r`
when every such buffer write is flushed below `r`. -/
theorem bufBelow_eq_writeBelow {P : TPomset Loc Val} (ω : Balancing P) (r : P.E) (x : Loc)
    (hfl : ∀ b v₁, P.label b = .bufWrite x v₁ → P.lt b r → P.lt (ω.img b) r) :
    bufBelow P r x = writeBelow P r x := by
  have hlab : ∀ b v₁, P.label b = .bufWrite x v₁ → P.label (ω.img b) = .write x v₁ :=
    fun b v₁ hv => by rw [Img.label_img ω (isBufWrite_of_eq hv), hv]; rfl
  let f : {a : P.E // P.lt a r ∧ ∃ v, P.label a = .bufWrite x v} →
      {a : P.E // P.lt a r ∧ ∃ v, P.label a = .write x v} := fun b =>
    ⟨ω.img b.1, by
      obtain ⟨v₁, hv⟩ := b.2.2
      exact ⟨hfl _ _ hv b.2.1, v₁, hlab _ _ hv⟩⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun a b hab => ?_, fun g => ?_⟩)
  · obtain ⟨v₁, hv₁⟩ := a.2.2
    obtain ⟨v₂, hv₂⟩ := b.2.2
    exact Subtype.ext (Img.img_inj_buf ω (isBufWrite_of_eq hv₁) (isBufWrite_of_eq hv₂)
      (congrArg Subtype.val hab))
  · obtain ⟨u, hu⟩ := g.2.2
    obtain ⟨b, hb, hbg⟩ := Img.exists_img ω (show (P.label g.1).IsWrite by rw [hu]; trivial)
    have hbl : P.label b = .bufWrite x u := by
      have := Img.label_img ω hb
      rw [hbg, hu] at this
      revert this hb; cases P.label b <;> simp [Act.unbuffer, Act.IsBufWrite]
      intro h₁ h₂; exact ⟨h₁.symm, h₂.symm⟩
    refine ⟨⟨b, P.lt_trans (hbg ▸ Img.lt_img ω hb) g.2.1, u, hbl⟩, Subtype.ext ?_⟩
    exact hbg

/-- Lemma 4.2 (restricted to buffer writes to `x`) holds for the footprints of §3.4. -/
theorem lemma42_holds : Task.lemma42 Loc Val := by
  intro P ω Λ hΛ s hs z₁ _ r x v hr hfl i v' hi hiw hmax
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (buf_init_of_read hs r x v hr)
  have hez : e = .zero := z₁ x e he
  have hm := read_memory hs r x v _ _ hr (split_at_pos hΛ r) e he (by
    rw [hez, bufBelow_eq_writeBelow ω r x hfl]; simp [BEntry.count])
  rw [lastWrite_take Λ _ x i v' hi hiw hmax] at hm
  exact Option.some.inj hm

end Silmaril.Proofs.Semantics.SparcTso.Soundness
