module

public import Silmaril.Proofs.Semantics.SparcTso.Litmus.ReadEnv
public import Silmaril.Proofs.Semantics.SparcTso.Execution.Compose

/-!
# Proofs: the store-buffering cycle

In `P₁ ∥ P₂`, let `P₁` write `x` before it reads `y`, and `P₂` write `y` before it
reads `x`, where neither component touches the location the other writes, and no
write supplies the value read. Then `P₁ ∥ P₂` has no TSO execution: each read must
precede the other component's write in any linearisation (`read_sees_env`), which
together with the two program orders is a cycle.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Execution
open Silmaril.Proofs.Semantics.SparcTso

universe u v w

variable {Loc : Type v} {Val : Type w}

theorem lastWrite_mem [DecidableEq Loc] {l : List (Loc × Val)} {y : Loc} {u : Val}
    (h : lastWrite l y = some u) : (y, u) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨y', u'⟩ := p
    simp only [lastWrite] at h
    cases hl : lastWrite l y with
    | some u'' => rw [hl] at h; cases h; exact List.mem_cons_of_mem _ (ih hl)
    | none =>
      rw [hl, Option.none_or] at h
      split_ifs at h with hy
      · obtain rfl := hy
        obtain rfl := Option.some_injective _ h
        exact List.mem_cons_self

theorem lastWrite_ne_none [DecidableEq Loc] {l : List (Loc × Val)} {y : Loc} {u : Val}
    (h : (y, u) ∈ l) : lastWrite l y ≠ none := by
  intro hn
  have := (Footprint.lastWrite_isSome l y).2 (List.mem_map.2 ⟨_, h, rfl⟩)
  rw [hn] at this; cases this

theorem gw_parLeftProj {P₁ P₂ : Pomset.{u} (Act Loc Val)} (x : Slot (Pomset.par P₁ P₂)) :
    (Slot.parLeftProj x).bind Slot.globalWrite = Slot.globalWrite x := by
  rcases x with (a | b) | w
  · rfl
  · cases h : P₂.label b <;> simp [Slot.parLeftProj, Slot.globalWrite, Slot.label, Pomset.par, h]
  · rfl

theorem gw_parRightProj {P₁ P₂ : Pomset.{u} (Act Loc Val)} (x : Slot (Pomset.par P₁ P₂)) :
    (Slot.parRightProj x).bind Slot.globalWrite = Slot.globalWrite x := by
  rcases x with (a | b) | w
  · cases h : P₁.label a <;> simp [Slot.parRightProj, Slot.globalWrite, Slot.label, Pomset.par, h]
  · rfl
  · rfl

theorem globalWrites_parLeftProj {P₁ P₂ : Pomset.{u} (Act Loc Val)}
    (l : List (Slot (Pomset.par P₁ P₂))) :
    globalWrites (l.filterMap Slot.parLeftProj) = globalWrites l := by
  simp only [globalWrites, List.filterMap_filterMap, gw_parLeftProj]

theorem globalWrites_parRightProj {P₁ P₂ : Pomset.{u} (Act Loc Val)}
    (l : List (Slot (Pomset.par P₁ P₂))) :
    globalWrites (l.filterMap Slot.parRightProj) = globalWrites l := by
  simp only [globalWrites, List.filterMap_filterMap, gw_parRightProj]

theorem mem_globalWrites {P : Pomset.{u} (Act Loc Val)} {es : List P.E} {y : Loc} {u : Val}
    (h : (y, u) ∈ globalWrites (es.map .inl)) : ∃ e ∈ es, P.label e = .write y u := by
  simp only [globalWrites, List.mem_filterMap, List.mem_map] at h
  obtain ⟨_, ⟨e, he, rfl⟩, hw⟩ := h
  refine ⟨e, he, ?_⟩
  simp only [Slot.globalWrite, Slot.label] at hw
  split at hw
  · rename_i y' v' hl; cases hw; exact hl
  · cases hw

theorem globalWrites_of_mem {P : Pomset.{u} (Act Loc Val)} {es : List P.E} {e : P.E}
    {y : Loc} {u : Val} (he : e ∈ es) (hl : P.label e = .write y u) :
    (y, u) ∈ globalWrites (es.map .inl) := by
  simp only [globalWrites, List.mem_filterMap, List.mem_map]
  exact ⟨_, ⟨e, he, rfl⟩, by simp [Slot.globalWrite, Slot.label, hl]⟩

theorem idx_facts {α : Type*} [DecidableEq α] {es A B : List α} {m : α} (hnd : es.Nodup)
    (h : es = A ++ m :: B) :
    (∀ e ∈ A, es.idxOf e < es.idxOf m) ∧ (∀ e ∈ B, es.idxOf m < es.idxOf e) := by
  subst h
  have hmA : m ∉ A := fun hm => (List.nodup_append.1 hnd).2.2 m hm m List.mem_cons_self rfl
  have hm : (A ++ m :: B).idxOf m = A.length := by
    rw [List.idxOf_append_of_notMem hmA, List.idxOf_cons_self]; rfl
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [hm, List.idxOf_append_of_mem he]; exact List.idxOf_lt_length_of_mem he
  · have heA : e ∉ A := fun h' => (List.nodup_append.1 hnd).2.2 e h' e
      (List.mem_cons_of_mem _ he) rfl
    have hem : e ≠ m := fun h' => (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (h' ▸ he)
    rw [hm, List.idxOf_append_of_notMem heA, List.idxOf_cons_ne _ (Ne.symm hem)]
    omega

variable [DecidableEq Loc]

theorem par_cycle {P₁ P₂ : Pomset.{u} (Act Loc Val)} [Nonempty P₁.E] [Nonempty P₂.E]
    {x y : Loc} {rvy rvx : Val} {wx ry : P₁.E} {wy rx : P₂.E}
    (hwx : ∃ v, P₁.label wx = .write x v) (hry : P₁.label ry = .read y rvy)
    (hwy : ∃ v, P₂.label wy = .write y v) (hrx : P₂.label rx = .read x rvx)
    (o₁ : P₁.lt wx ry) (o₂ : P₂.lt wy rx)
    (n₁ : ∀ e v, P₁.label e ≠ .write y v ∧ P₁.label e ≠ .bufWrite y v)
    (n₂ : ∀ e v, P₂.label e ≠ .write x v ∧ P₂.label e ≠ .bufWrite x v)
    (v₁ : ∀ e v, P₁.label e = .write x v → v ≠ rvx)
    (v₂ : ∀ e v, P₂.label e = .write y v → v ≠ rvy)
    {r : BState Loc Val × BState Loc Val} (h : r ∈ Exec (Pomset.par P₁ P₂)) : False := by
  classical
  obtain ⟨-, Λ, hΛ, s, ⟨hs, -, -⟩, -, -⟩ := h
  have hΛe := lin_eq_map hΛ
  obtain ⟨hnd, hall, hpw⟩ := (lin_iff_pairwise (events Λ)).1 (hΛe ▸ hΛ)
  set es := events Λ
  have hp : s ∈ pomsetFp (Pomset.par P₁ P₂) (es.map .inl) := hΛe ▸ hs
  rw [pomsetFp_par_par] at hp
  obtain ⟨s₁, hs₁, s₂, hs₂, z₁, -, z₂, -, -, -, -⟩ := hp
  -- the reader `ry` precedes every `y`-write of `P₂`
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (hall (Sum.inl ry : (Pomset.par P₁ P₂).E))
  have hy := read_sees_env hs₁ n₁ (z₁ y) hry (A := (A.map .inl).filterMap Slot.parLeftProj)
    (B := (B.map .inl).filterMap Slot.parLeftProj)
    (by rw [hAB]; simp only [List.map_append, List.filterMap_append]; rfl)
  rw [globalWrites_parLeftProj] at hy
  have hwyA : (Sum.inr wy : (Pomset.par P₁ P₂).E) ∉ A := by
    intro hm
    obtain ⟨v, hv⟩ := hwy
    have hmem := globalWrites_of_mem (P := Pomset.par P₁ P₂) hm hv
    rcases hy with hy | ⟨hn, -⟩
    · obtain ⟨e, -, he⟩ := mem_globalWrites (lastWrite_mem hy)
      rcases e with a | b
      · exact (n₁ a rvy).1 he
      · exact v₂ b rvy he rfl
    · exact lastWrite_ne_none hmem hn
  -- the reader `rx` precedes every `x`-write of `P₁`
  obtain ⟨C, D, hCD⟩ := List.append_of_mem (hall (Sum.inr rx : (Pomset.par P₁ P₂).E))
  have hx := read_sees_env hs₂ n₂ (z₂ x) hrx (A := (C.map .inl).filterMap Slot.parRightProj)
    (B := (D.map .inl).filterMap Slot.parRightProj)
    (by rw [hCD]; simp only [List.map_append, List.filterMap_append]; rfl)
  rw [globalWrites_parRightProj] at hx
  have hwxC : (Sum.inl wx : (Pomset.par P₁ P₂).E) ∉ C := by
    intro hm
    obtain ⟨v, hv⟩ := hwx
    have hmem := globalWrites_of_mem (P := Pomset.par P₁ P₂) hm hv
    rcases hx with hx | ⟨hn, -⟩
    · obtain ⟨e, -, he⟩ := mem_globalWrites (lastWrite_mem hx)
      rcases e with a | b
      · exact v₁ a rvx he rfl
      · exact (n₂ b rvx).1 he
    · exact lastWrite_ne_none hmem hn
  -- positions
  have mem_split : ∀ {A B : List (Pomset.par P₁ P₂).E} {m e : (Pomset.par P₁ P₂).E}, es = A ++ m :: B → e ≠ m →
      e ∉ A → e ∈ B := fun {A B m e} h hne hA => by
    have := hall e; rw [h] at this
    rcases List.mem_append.1 this with h | h
    · exact absurd h hA
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hne
      · exact h
  have hwyB : (Sum.inr wy : (Pomset.par P₁ P₂).E) ∈ B := mem_split hAB (by intro h; cases h) hwyA
  have hwxD : (Sum.inl wx : (Pomset.par P₁ P₂).E) ∈ D := mem_split hCD (by intro h; cases h) hwxC
  have hwxA : (Sum.inl wx : (Pomset.par P₁ P₂).E) ∈ A := by
    have hB : (Sum.inl wx : (Pomset.par P₁ P₂).E) ∉ B := fun hm => by
      rw [hAB, List.pairwise_append] at hpw
      exact (List.pairwise_cons.1 hpw.2.1).1 _ hm o₁
    have := hall (Sum.inl wx : (Pomset.par P₁ P₂).E); rw [hAB] at this
    rcases List.mem_append.1 this with h | h
    · exact h
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd o₁ (P₁.lt_irrefl _)
      · exact absurd h hB
  have hwyC : (Sum.inr wy : (Pomset.par P₁ P₂).E) ∈ C := by
    have hD : (Sum.inr wy : (Pomset.par P₁ P₂).E) ∉ D := fun hm => by
      rw [hCD, List.pairwise_append] at hpw
      exact (List.pairwise_cons.1 hpw.2.1).1 _ hm o₂
    have := hall (Sum.inr wy : (Pomset.par P₁ P₂).E); rw [hCD] at this
    rcases List.mem_append.1 this with h | h
    · exact h
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd o₂ (P₂.lt_irrefl _)
      · exact absurd h hD
  have i₁ := (idx_facts hnd hAB).1 _ hwxA
  have i₂ := (idx_facts hnd hAB).2 _ hwyB
  have i₃ := (idx_facts hnd hCD).1 _ hwyC
  have i₄ := (idx_facts hnd hCD).2 _ hwxD
  omega

end Silmaril.Proofs.Semantics.SparcTso.Litmus
