module

public import Silmaril.Data.Layout.Relations.Defs

public section

namespace Silmaril.Proofs.Data.Layout.Relations

open Silmaril.Data.Layout Silmaril.Data.Layout.Relations

private theorem checkEntries_sound (rename : String → String) {es fs : List Enumerator}
    (h : checkEntries rename es fs = true) :
    List.Forall₂ (Enumerator.Corresponds rename) es fs := by
  induction es generalizing fs with
  | nil => cases fs <;> simp_all [checkEntries]
  | cons e es ih =>
    cases fs with
    | nil => simp [checkEntries] at h
    | cons f fs =>
      simp only [checkEntries, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons h.1 (ih h.2)

theorem structuralCheck_sound {names : Names} {a b : Ty}
    (h : structuralCheck names a b = true) : Structural names a b := by
  revert h
  apply structuralCheck.induct
    (motive_1 := fun a b => structuralCheck names a b = true → Structural names a b)
    (motive_2 := fun tag fs gs => checkFields names tag fs gs = true →
      fs.map (fun f => names.field tag f.1) = gs.map Prod.fst ∧
      List.Forall₂ (fun f g => Structural names f.2 g.2) fs gs)
  · intro k u l v h
    simp [structuralCheck] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .integer _ _
  · intro n a m b ih h
    simp [structuralCheck] at h
    obtain ⟨rfl, h⟩ := h
    exact .array _ (ih h)
  · intro k a fs l b gs ih h
    simp [structuralCheck] at h
    obtain ⟨⟨rfl, htag⟩, hfields⟩ := h
    obtain ⟨hnames, hfields⟩ := ih hfields
    exact .record htag hnames hfields
  · intro a es b fs h
    simp [structuralCheck] at h
    exact .enum h.1 (checkEntries_sound _ h.2)
  · intro a b hi ha hr he h
    cases a <;> cases b <;> first
      | exact (hi _ _ _ _ rfl rfl).elim
      | exact (ha _ _ _ _ rfl rfl).elim
      | exact (hr _ _ _ _ _ _ rfl rfl).elim
      | exact (he _ _ _ _ rfl rfl).elim
      | simp [structuralCheck] at h
  · intro _ _
    exact ⟨rfl, .nil⟩
  · intro tag a t fs b u gs ihT ihFs h
    simp only [checkFields, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hname, htype⟩, hrest⟩ := h
    obtain ⟨hnames, hfields⟩ := ihFs hrest
    exact ⟨by simp [hname, hnames], .cons (ihT htype) hfields⟩
  · intro fs tag gs hn hc h
    cases fs <;> cases gs <;> first
      | exact (hn rfl rfl).elim
      | rename_i f _ g _
        obtain ⟨_, _⟩ := f
        obtain ⟨_, _⟩ := g
        exact (hc _ _ _ _ _ _ rfl rfl).elim
      | simp [checkFields] at h

private theorem memberShapes_pow2 {fs : List (String × Ty)} {ls : List ObjectLayout}
    (p : AbiProfile)
    (h : List.Forall₂ (fun f l => l.root.shape.WF ∧ LaysOut p f.2 l) fs ls) :
    ∀ s ∈ ls.map (·.root.shape), Pow2 s.align := by
  induction h with
  | nil => simp
  | cons first _ ih =>
    intro s hs
    simp only [List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact first.1.pow2
    · exact ih s hs

private theorem layout_sound_wf {p : AbiProfile} {t : Ty} {l : ObjectLayout}
    (h : layout p t = some l) : l.root.shape.WF ∧ LaysOut p t l := by
  revert l h
  apply layout.induct (p := p)
    (motive_1 := fun t => ∀ l, layout p t = some l → l.root.shape.WF ∧ LaysOut p t l)
    (motive_2 := fun fs => ∀ ls, layoutFields p fs = some ls →
      List.Forall₂ (fun f l => l.root.shape.WF ∧ LaysOut p f.2 l) fs ls)
  · intro k u l h
    cases hs : p.model.intShape k.kind with
    | none => simp [layout, hs] at h
    | some s =>
      by_cases hp : 0 < s.size
      · simp [layout, hs, hp] at h
        subst l
        exact ⟨p.wf.int _ _ hs, .integer hs hp⟩
      · simp [layout, hs, hp] at h
  · intro n t hn ih l h
    cases ht : layout p t with
    | none => simp [layout, hn, ht] at h
    | some lt =>
      simp [layout, hn, ht] at h
      subst l
      obtain ⟨hw, hr⟩ := ih lt ht
      exact ⟨⟨hw.pow2, Nat.dvd_mul_left_of_dvd hw.dvd _⟩, .array hn hr⟩
  · intro n t hn l h
    simp [layout, hn] at h
  · intro k tag fs hn ih l h
    cases hf : layoutFields p fs with
    | none => simp [layout, hn, hf] at h
    | some ls =>
      simp [layout, hn, hf] at h
      subst l
      have hfields := ih ls hf
      have hp := kindPlace_wf k (memberShapes_pow2 p hfields)
      exact ⟨hp.shape, .record hn (hfields.imp fun _ _ h => h.2) hp⟩
  · intro k tag fs hn l h
    simp [layout, hn] at h
  · intro tag es he l h
    simp [layout, he] at h
    subst l
    exact ⟨p.wf.int _ _ he.2.2.1, .enum he.1 he.2⟩
  · intro tag es he l h
    simp [layout, he] at h
  · intro ls h
    cases h
    exact .nil
  · intro name t fs ihT ihFs ls h
    cases ht : layout p t with
    | none => simp [layoutFields, ht] at h
    | some l =>
      cases hf : layoutFields p fs with
      | none => simp [layoutFields, ht, hf] at h
      | some rest =>
        simp [layoutFields, ht, hf] at h
        subst ls
        exact .cons (ihT _ ht) (ihFs _ hf)

theorem layout_sound {p : AbiProfile} {t : Ty} {l : ObjectLayout}
    (h : layout p t = some l) : LaysOut p t l :=
  (layout_sound_wf h).2

theorem layoutCheck_sound {p q : AbiProfile} {a b : Ty}
    (h : layoutCheck p q a b = true) : LayoutRelated p q a b := by
  cases ha : layout p a <;> cases hb : layout q b <;> simp [layoutCheck, ha, hb] at h
  subst h
  exact ⟨_, layout_sound ha, layout_sound hb⟩

theorem checkProfiles_sound {names : Names} {pairs : List (AbiProfile × AbiProfile)} {a b : Ty}
    (h : checkProfiles names pairs a b = true) :
    pairs ≠ [] ∧ Structural names a b ∧ ∀ pair ∈ pairs, LayoutRelated pair.1 pair.2 a b := by
  simp only [checkProfiles, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  exact ⟨h.1.1, structuralCheck_sound h.1.2, fun pair hm => layoutCheck_sound (h.2 pair hm)⟩

theorem mem_directPadding {o : Observation} {byte : Nat} :
    byte ∈ o.directPadding ↔ o.IsDirectPadding byte := by
  cases h : o.aggregate <;> simp [Observation.directPadding, Observation.IsDirectPadding, h]

theorem struct_tail_is_padding {members : List ObjectLayout} {byte : Nat}
    (hp : ∀ s ∈ members.map (·.root.shape), 0 < s.align)
    (lo : placeEnd 0 (members.map (·.root.shape)) ≤ byte)
    (hi : byte < (ObjectLayout.record .struct members).root.shape.size) :
    (ObjectLayout.record .struct members).root.IsDirectPadding byte := by
  refine ⟨hi, fun s hs => Or.inr ?_⟩
  exact Nat.le_trans (place_end_le 0 hp s hs) lo

private theorem maxSize_le_iff {shapes : List Shape} {byte : Nat} :
    maxSize shapes ≤ byte ↔ ∀ s ∈ shapes, s.size ≤ byte := by
  induction shapes with
  | nil => simp [maxSize]
  | cons s ss ih => simp [maxSize, Nat.max_le, ih]

theorem union_directPadding_iff {members : List ObjectLayout} {byte : Nat} :
    (ObjectLayout.record .union members).root.IsDirectPadding byte ↔
      maxSize (members.map (·.root.shape)) ≤ byte ∧
        byte < (ObjectLayout.record .union members).root.shape.size := by
  change (_ ∧ ∀ s ∈ (members.map (·.root.shape)).map (fun s => Slot.mk 0 s.size s.align),
    byte < s.off ∨ s.endOff ≤ byte) ↔ _
  rw [maxSize_le_iff, and_comm]
  simp only [List.forall_mem_map, Slot.endOff, Nat.zero_add, Nat.not_lt_zero, false_or]

end Silmaril.Proofs.Data.Layout.Relations
