module

public import Silmaril.Formats.Compression.Lossless.Lawful.Defs
public import Silmaril.Formats.Compression.Lossless.Rel.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Lawful

open Silmaril.Formats.Compression.Lossless

universe u v w

section Run

variable {ε : Type u} {α : Type v} {I : Type v} {O : Type w}

theorem decodeSound_mono {decode : Run ε Bytes α} {R S : Rel α} (sound : decode.DecodeSound R)
    (le : R ≤ S) : decode.DecodeSound S :=
  fun s x h => le s x (sound s x h)

theorem encodeSound_mono {encode : Run ε α Bytes} {R S : Rel α} (sound : encode.EncodeSound R)
    (le : R ≤ S) : encode.EncodeSound S :=
  fun x s h => le s x (sound x s h)

theorem lossless {encode : Run ε α Bytes} {decode : Run ε Bytes α} {R : Rel α} (lawful : R.Lawful)
    (encodeSound : encode.EncodeSound R) (decodeSound : decode.DecodeSound R)
    {x y : α} {stored : Bytes} (encoded : encode x (.ok stored))
    (decoded : decode stored (.ok y)) : y = x :=
  lawful (decodeSound stored y decoded) (encodeSound x stored encoded)

theorem sound_complete_iff {decode : Run ε Bytes α} {R : Rel α} (sound : decode.DecodeSound R)
    (complete : decode.DecodeComplete R) (stored : Bytes) (x : α) :
    decode stored (.ok x) ↔ R stored x :=
  ⟨sound stored x, complete stored x⟩

theorem ofFunction_deterministic (f : I → Except ε O) : (Run.ofFunction f).Deterministic :=
  fun _ _ _ h h' => h.symm.trans h'

theorem ofFunction_progress (f : I → Except ε O) : (Run.ofFunction f).Progress :=
  fun input => ⟨f input, rfl⟩

end Run

theorem ofWhole_sound_iff {run : Checker} {e : Extension} :
    (Run.ofWhole run).DecodeSound e ↔ run.Sound e := by
  constructor
  · intro sound s p h
    exact sound s p (by simp [Run.ofWhole, h])
  · intro sound s p h
    unfold Run.ofWhole at h
    cases hr : run s with
    | none => simp [hr] at h
    | some out =>
      simp [hr] at h
      subst h
      exact sound s _ hr

theorem ofWhole_deterministic (run : Checker) : (Run.ofWhole run).Deterministic := by
  intro s o o' h h'
  unfold Run.ofWhole at h h'
  cases hr : run s <;> simp [hr] at h h' <;> rw [h, h']

section Table

variable {α : Type v} {Id : Type}

theorem table_lawful_of_le {t u : Table α Id} (le : t.le u) (lawful : u.Lawful) : t.Lawful := by
  intro id e h
  obtain ⟨f, hf, ef⟩ := le id e h
  exact lawful_of_le ef (lawful id f hf)

theorem meet_lawful_left {t : Table α Id} (u : Table α Id) (lawful : t.Lawful) : (t.meet u).Lawful := by
  intro id g h
  simp only [Table.meet, Table.lookup] at h
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at h
  rename_i e f
  subst h
  intro x y stored h h'
  exact lawful id e ht h.1 h'.1

theorem join_lawful {t u : Table α Id} (lt : t.Lawful) (lu : u.Lawful)
    (compatible : ∀ id e f, t.lookup id = some e → u.lookup id = some f → e.Compatible f) :
    (t.join u).Lawful := by
  intro id g h
  simp only [Table.join, Table.lookup] at h
  cases ht : t.bindings id <;> cases hu : u.bindings id <;> simp [ht, hu] at h
  · subst h; exact lu id _ hu
  · subst h; exact lt id _ ht
  · rename_i e f
    subst h
    intro x y stored h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact lt id e ht h h'
    · exact compatible id e f ht hu h h'
    · exact (compatible id e f ht hu h' h).symm
    · exact lu id f hu h h'

theorem fill_lawful {Id : Type} {P : PMap α Id} (lawful : ∀ k e, P k = some e → e.Lawful) (k : Id) :
    (fill P k).Lawful := by
  unfold fill
  cases h : P k with
  | bot => exact bot_lawful
  | coe e => exact lawful k e h

end Table

end Silmaril.Proofs.Formats.Compression.Lossless.Lawful
