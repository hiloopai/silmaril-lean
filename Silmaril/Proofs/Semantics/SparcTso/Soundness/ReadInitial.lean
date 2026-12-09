module

public import Silmaril.Proofs.Semantics.SparcTso.Soundness.Order
public import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms
public import Silmaril.Semantics.SparcTso.Footprint.Thms

/-!
# The Vc step of Theorem 4.4

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1, axiom Vc. By induction on the
derivation of `(σ,τ) ∈ ⟦P⟧_Λ`: a read `r = (x=v)` that has no global write to `x`
before it in `Λ`, and no buffer write to `x` below it in `<_P`, reads `σ(x) = v`,
provided `σ` holds no pending write to `x̄`.

The `Seq` case uses a frame lemma (`buf_final_none`): a pomset with no write of
either kind to `x` leaves `x̄` out of its final state. It also uses Cor. 3.16
(`FP.final_glob`).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Soundness

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-! ## Frame -/

theorem act_buf_final_none {a : Act Loc Val} {x : Loc} (ha : ∀ v, a ≠ .bufWrite x v ∧ a ≠ .write x v)
    {f : Footstep Loc Val} (hf : f ∈ a.footprint) : f.2 (.buf x) = none := by
  cases a with
  | read y v' =>
    rcases hf with rfl | ⟨n, rfl⟩ <;> rfl
  | bufWrite y v' =>
    obtain ⟨_, _, rfl⟩ := hf
    have : y ≠ x := fun h => (ha v').1 (h ▸ rfl)
    simp [bf, Ne.symm this]
  | write y v' =>
    obtain ⟨_, _, _, rfl⟩ := hf
    have : y ≠ x := fun h => (ha v').2 (h ▸ rfl)
    simp [BState.union, gl, bf, Ne.symm this]
  | skip =>
    rcases hf with rfl; rfl

/-- A pomset with no buffer or global write to `x` leaves `x̄` out of its final state. -/
theorem buf_final_none {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) (hP : ∀ e v, P.label e ≠ .bufWrite x v ∧ P.label e ≠ .write x v) :
    s.2 (.buf x) = none := by
  induction h with
  | act P e he L₁ L₂ s hs =>
    obtain ⟨_, ⟨a, ha, f, hf, -, rfl⟩, b, hb, -, rfl⟩ := hs
    simp only [Footstep.seq, BState.upd_apply, (envFp_no_buf ha x).2, (envFp_no_buf hb x).2,
      act_buf_final_none (hP e) hf]
    rfl
  | seq P D _ Λ₁ Λ₂ s₁ s₂ _ _ _ ih₁ ih₂ =>
    simp only [Footstep.seq, BState.upd_apply, ih₁ fun e v => hP e.1 v,
      ih₂ fun e v => hP e.1 v]
    rfl
  | par P D _ Λ s₁ s₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    change (s₁.2 (.buf x)).or (s₂.2 (.buf x)) = none
    rw [ih₁ fun e v => hP e.1 v, ih₂ fun e v => hP e.1 v]; rfl

/-! ## Lists -/

theorem lastWrite_none {L : List (Loc × Val)} {x : Loc} (h : ∀ w ∈ L, w.1 ≠ x) :
    lastWrite L x = none := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨y, w⟩ := a
    have hy : y ≠ x := h (y, w) (by simp)
    simp [lastWrite, ih fun w hw => h w (by simp [hw]), hy]

omit [DecidableEq Loc] in
theorem globalWrite_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop) (a : Slot (P.induced D)) :
    (Slot.lift D a).globalWrite = a.globalWrite := by
  cases a <;> rfl

omit [DecidableEq Loc] in
theorem globalWrites_map_lift' {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (Λ : List (Slot (P.induced D))) : globalWrites (Λ.map (Slot.lift D)) = globalWrites Λ := by
  unfold globalWrites
  rw [List.filterMap_map]
  exact List.filterMap_congr fun a _ => globalWrite_lift D a

omit [DecidableEq Loc] in
/-- Pull a split `A ++ inl r :: B` of `Λ.map lift` back to `Λ`. -/
theorem split_map_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    {Λ : List (Slot (P.induced D))} {A B : List (Slot P)} {r : P.E}
    (h : Λ.map (Slot.lift D) = A ++ .inl r :: B) :
    ∃ (hr : D r) (A' B' : List (Slot (P.induced D))),
      Λ = A' ++ .inl ⟨r, hr⟩ :: B' ∧ A'.map (Slot.lift D) = A := by
  obtain ⟨A', R, rfl, hA, hR⟩ := List.map_eq_append_iff.1 h
  obtain ⟨r', B', rfl, hr', -⟩ := List.map_eq_cons_iff.1 hR
  cases r' with
  | inl e =>
    simp only [Slot.lift, Sum.inl.injEq] at hr'
    subst hr'
    exact ⟨e.2, A', B', rfl, hA⟩
  | inr _ => simp [Slot.lift] at hr'

omit [DecidableEq Loc] in
theorem mem_globalWrites {P : Pomset.{u} (Act Loc Val)} {A : List (Slot P)} {e : P.E}
    (he : Sum.inl e ∈ A) {x : Loc} {v : Val} (hl : P.label e = .write x v) :
    (x, v) ∈ globalWrites A := by
  unfold globalWrites
  exact List.mem_filterMap.2 ⟨_, he, by simp [Slot.globalWrite, Slot.label, hl]⟩

/-! ## The Vc step -/

/-- The Vc step, for any footstep of `⟦P⟧_Λ` whose initial state holds no pending
write to `x̄`. -/
theorem read_initial {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) :
    ∀ (r : P.E) (x : Loc) (v : Val) (A B : List (Slot P)), P.label r = .read x v →
      Λ = A ++ .inl r :: B → (∀ w ∈ globalWrites A, w.1 ≠ x) →
      (∀ b v₁, P.label b = .bufWrite x v₁ → ¬ P.lt b r) →
      (∀ e, s.1 (.buf x) = some e → e = .zero) → s.1 (.glob x) = some v := by
  induction h with
  | act P e he L₁ L₂ s hs =>
    intro r x v A B hr hΛ hA _ hz
    obtain rfl := he r
    -- `A = L₁.map inr`.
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
    have hL₁ : ∀ w ∈ L₁, w.1 ≠ x := by
      intro w hw
      apply hA w
      unfold globalWrites
      rw [List.filterMap_map]
      exact List.mem_filterMap.2 ⟨w, hw, rfl⟩
    obtain ⟨_, ⟨a, ha, f, hf, -, rfl⟩, b, hb, -, rfl⟩ := hs
    have ha1 : a.1 (.glob x) = none := by
      cases h' : a.1 (.glob x) with
      | none => rfl
      | some _ =>
        obtain ⟨v', hv'⟩ := (envFp_dom_iff ha x).1 (by simp [h'])
        exact absurd rfl (hL₁ _ hv')
    have ha2 : a.2 (.glob x) = none := by
      rw [((mem_envFp_iff _ _).1 ha).2.2.2 x]; exact lastWrite_none hL₁
    have ha1b := (envFp_no_buf ha x).1
    have ha2b := (envFp_no_buf ha x).2
    rw [hr] at hf
    rcases hf with rfl | ⟨n, rfl⟩
    · simp [Footstep.seq, BState.union, BState.sdiff, ha1, ha2, gl]
    · exfalso
      have := hz (BEntry.mk v (n + 1))
        (by simp [Footstep.seq, BState.union, BState.sdiff, ha1b, ha2b, bf])
      cases this
  | seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ _ ok ih₁ ih₂ =>
    intro r x v A B hr hΛ hA hb hz
    have hz₁ : ∀ e, s₁.1 (.buf x) = some e → e = .zero := fun e he =>
      hz e (by simp [Footstep.seq, BState.union, he])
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
      have := ih₁ ⟨r, hDr⟩ x v A₁ B₁ hr rfl
        (by rw [← globalWrites_map_lift', hA₁]; exact hA)
        (fun b v₁ hbl hlt => hb b.1 v₁ hbl hlt) hz₁
      simp [Footstep.seq, BState.union, this]
    · -- `r` lies in the second part; the first part is below `r`.
      obtain ⟨hDr, C₂, B₂, rfl, hC₂⟩ := split_map_lift (fun e => ¬ D e) h₂'
      have hAw : ∀ w ∈ globalWrites (Λ₁.map (Slot.lift D)), w.1 ≠ x := fun w hw =>
        hA w (by rw [hAc, globalWrites_append]; exact List.mem_append_left _ hw)
      have hτb : s₁.2 (.buf x) = none := by
        refine buf_final_none h₁ x fun e v' => ⟨fun hl => hb e.1 v' hl (hD _ _ e.2 hDr), ?_⟩
        intro hl
        have hm : (Sum.inl e.1 : Slot P) ∈ Λ₁.map (Slot.lift D) :=
          List.mem_map.2 ⟨_, FP.mem h₁ e, rfl⟩
        exact hAw _ (mem_globalWrites hm hl) rfl
      have hτg : s₁.2 (.glob x) = none := by
        rw [FP.final_glob h₁ x, ← globalWrites_map_lift' D]
        exact lastWrite_none hAw
      have hz₂ : ∀ e, s₂.1 (.buf x) = some e → e = .zero := by
        intro e he
        cases h1 : s₁.1 (.buf x) with
        | some e' =>
          have := ok (.buf x) e' e (by rw [BState.upd_apply, hτb, h1]; rfl) he
          exact this ▸ hz₁ e' h1
        | none =>
          exact hz e (by simp [Footstep.seq, BState.union, BState.sdiff, h1, hτb, he])
      have hv := ih₂ ⟨r, hDr⟩ x v C₂ B₂ hr rfl
        (fun w hw => hA w (by
          rw [hAc, globalWrites_append, ← hC₂, globalWrites_map_lift' (fun e => ¬ D e)]
          exact List.mem_append_right _ hw))
        (fun b v₁ hbl hlt => hb b.1 v₁ hbl hlt) hz₂
      cases h1 : s₁.1 (.glob x) with
      | some u =>
        have := ok (.glob x) u v (by rw [BState.upd_apply, hτg, h1]; rfl) hv
        simp [Footstep.seq, BState.union, h1, this]
      | none => simp [Footstep.seq, BState.union, BState.sdiff, h1, hτg, hv]
  | par P D hD Λ s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro r x v A B hr hΛ hA hb _
    by_cases hDr : D r
    · have hv := ih₁ ⟨r, hDr⟩ x v (A.filterMap (Slot.parProj D)) (B.filterMap (Slot.parProj D)) hr
        (by rw [hΛ]; simp [List.filterMap_append, Slot.parProj, hDr])
        (by rw [globalWrites_parProj]; exact hA)
        (fun b v₁ hbl hlt => hb b.1 v₁ hbl hlt) (fun e he => z₁ x e he)
      change (s₁.1 (.glob x)).or (s₂.1 (.glob x)) = some v
      rw [hv]; rfl
    · have hv := ih₂ ⟨r, hDr⟩ x v (A.filterMap (Slot.parProj fun e => ¬ D e))
        (B.filterMap (Slot.parProj fun e => ¬ D e)) hr
        (by rw [hΛ]; simp [List.filterMap_append, Slot.parProj, hDr])
        (by rw [globalWrites_parProj]; exact hA)
        (fun b v₁ hbl hlt => hb b.1 v₁ hbl hlt) (fun e he => z₂ x e he)
      change (s₁.1 (.glob x)).or (s₂.1 (.glob x)) = some v
      cases h1 : s₁.1 (.glob x) with
      | some u => rw [c (.glob x) u v h1 hv]; rfl
      | none => rw [hv]; rfl

omit [DecidableEq Loc] in
theorem split_at_pos {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} (h : Gamma P Λ) (r : P.E) :
    Λ = Λ.take (h.pos r) ++ .inl r :: Λ.drop (h.pos r + 1) := by
  obtain ⟨hi, hg⟩ := pos_spec h r
  conv_lhs => rw [← List.take_append_drop (h.pos r) Λ]
  rw [List.drop_eq_getElem_cons hi]
  congr 2

omit [DecidableEq Loc] in
theorem globalWrites_take {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {p : ℕ} {x : Loc}
    (h : ∀ j : Fin Λ.length, j.val < p → ¬ (Λ.get j).label.IsWriteTo x) :
    ∀ w ∈ globalWrites (Λ.take p), w.1 ≠ x := by
  intro w hw hwx
  obtain ⟨a, ha, hga⟩ := List.mem_filterMap.1 hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  simp only [List.length_take, lt_min_iff] at hk
  refine h ⟨k, hk.2⟩ hk.1 ?_
  rw [List.getElem_take] at hga
  simp only [List.get_eq_getElem]
  revert hga
  unfold Slot.globalWrite
  cases (Λ[k]).label <;> simp [Act.IsWriteTo]
  intro h₁; subst h₁; exact hwx

/-- The Vc step of Theorem 4.4 holds for the footprints of §3.4. -/
theorem readInitial_holds : Task.readInitial Loc Val := by
  intro P Λ hΛ s hs z₁ _ r x v hr hW hB
  exact read_initial hs r x v _ _ hr (split_at_pos hΛ r) (globalWrites_take hW) hB
    (fun e he => z₁ x e he)

end Silmaril.Proofs.Semantics.SparcTso.Soundness
