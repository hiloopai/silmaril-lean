module

public import Silmaril.Formats.Compression.Lossless.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Basic

/-! Order, monotonicity, encodability, fixed-name lattice operations and checker
soundness for codec tables. -/

public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u} {Id : Type}

/-- Extension inclusion is reflexive. -/
theorem ext_le_refl (e : Rel α) : e.le e := by
  apply Proofs.Formats.Compression.Lossless.Basic.ext_le_refl <;> assumption

theorem ext_le_trans {e f g : Rel α} (ef : e.le f) (fg : f.le g) : e.le g := by
  apply Proofs.Formats.Compression.Lossless.Basic.ext_le_trans <;> assumption

theorem le_refl (t : Table α Id) : t.le t := by
  apply Proofs.Formats.Compression.Lossless.Basic.le_refl <;> assumption

/-- Table inclusion is a preorder. -/
theorem le_trans {t u v : Table α Id} (tu : t.le u) (uv : u.le v) : t.le v := by
  apply Proofs.Formats.Compression.Lossless.Basic.le_trans <;> assumption

/-- Bindings survive widening: a bound id stays bound. -/
theorem bound_mono {t u : Table α Id} (tu : t.le u) {id : Id} (bound : t.Bound id) : u.Bound id := by
  apply Proofs.Formats.Compression.Lossless.Basic.bound_mono <;> assumption

/-- Interpretation is monotone. -/
theorem interpret_mono {t u : Table α Id} (tu : t.le u) (id : Id) :
    (t.interpret id).le (u.interpret id) := by
  apply Proofs.Formats.Compression.Lossless.Basic.interpret_mono <;> assumption

/-- Decoding is monotone in the table. -/
theorem decodes_mono {t u : Table α Id} (tu : t.le u) {id : Id} {s : Bytes} {p : α}
    (h : t.Decodes id s p) : u.Decodes id s p := by
  apply Proofs.Formats.Compression.Lossless.Basic.decodes_mono <;> assumption

/-- Decoding is the interpretation (missing ids decode nothing). -/
theorem decodes_iff_interpret {t : Table α Id} {id : Id} {s : Bytes} {p : α} :
    t.Decodes id s p ↔ t.interpret id s p := by
  apply Proofs.Formats.Compression.Lossless.Basic.decodes_iff_interpret <;> assumption

/-- A missing id decodes nothing. -/
theorem missing_not_decodes {t : Table α Id} {id : Id} (missing : t.lookup id = none)
    (s : Bytes) (p : α) : ¬ t.Decodes id s p := by
  apply Proofs.Formats.Compression.Lossless.Basic.missing_not_decodes <;> assumption

/-- `EncodableWithin` is monotone under table extension. -/
theorem encodableWithin_mono {t u : Table α Id} (tu : t.le u) {id : Id} {size : α → Nat} {n : Nat}
    (h : t.EncodableWithin id size n) : u.EncodableWithin id size n := by
  apply Proofs.Formats.Compression.Lossless.Basic.encodable_mono <;> assumption

/-- `EncodableUpTo` is monotone under table extension. -/
theorem encodable_mono {t u : Table Bytes Id} (tu : t.le u) {id : Id} {n : Nat}
    (h : t.EncodableUpTo id n) : u.EncodableUpTo id n :=
  encodableWithin_mono tu h

/-- `EncodableWithin` is antitone in the size bound. -/
theorem encodableWithin_antitone {t : Table α Id} {id : Id} {size : α → Nat} {m n : Nat} (mn : m ≤ n)
    (h : t.EncodableWithin id size n) : t.EncodableWithin id size m := by
  apply Proofs.Formats.Compression.Lossless.Basic.encodable_antitone <;> assumption

/-- `EncodableUpTo` is antitone in the length bound. -/
theorem encodable_antitone {t : Table Bytes Id} {id : Id} {m n : Nat} (mn : m ≤ n)
    (h : t.EncodableUpTo id n) : t.EncodableUpTo id m :=
  encodableWithin_antitone mn h

/-- The join decodes exactly what either table decodes. -/
theorem decodes_join_iff {t u : Table α Id} {id : Id} {s : Bytes} {p : α} :
    (t.join u).Decodes id s p ↔ t.Decodes id s p ∨ u.Decodes id s p := by
  apply Proofs.Formats.Compression.Lossless.Basic.decodes_join_iff <;> assumption

/-- The meet decodes exactly what both tables decode. -/
theorem decodes_meet_iff {t u : Table α Id} {id : Id} {s : Bytes} {p : α} :
    (t.meet u).Decodes id s p ↔ t.Decodes id s p ∧ u.Decodes id s p := by
  apply Proofs.Formats.Compression.Lossless.Basic.decodes_meet_iff <;> assumption

theorem le_join_left (t u : Table α Id) : t.le (t.join u) := by
  apply Proofs.Formats.Compression.Lossless.Basic.le_join_left <;> assumption

theorem le_join_right (t u : Table α Id) : u.le (t.join u) := by
  apply Proofs.Formats.Compression.Lossless.Basic.le_join_right <;> assumption

/-- The join is the least upper bound. -/
theorem join_le {t u v : Table α Id} (tv : t.le v) (uv : u.le v) : (t.join u).le v := by
  apply Proofs.Formats.Compression.Lossless.Basic.join_le <;> assumption

theorem meet_le_left (t u : Table α Id) : (t.meet u).le t := by
  apply Proofs.Formats.Compression.Lossless.Basic.meet_le_left <;> assumption

theorem meet_le_right (t u : Table α Id) : (t.meet u).le u := by
  apply Proofs.Formats.Compression.Lossless.Basic.meet_le_right <;> assumption

/-- The meet is the greatest lower bound. -/
theorem le_meet {t u v : Table α Id} (vt : v.le t) (vu : v.le u) : v.le (t.meet u) := by
  apply Proofs.Formats.Compression.Lossless.Basic.le_meet <;> assumption

theorem inter_deterministic_left {e : Rel α} (f : Rel α) (det : e.Deterministic) :
    (e.inter f).Deterministic := by
  apply Proofs.Formats.Compression.Lossless.Basic.inter_deterministic_left <;> assumption

/-- Meets preserve determinism of the left table. -/
theorem meet_deterministic {t u : Table α Id}
    (det : ∀ id e, t.lookup id = some e → e.Deterministic) :
    ∀ id g, (t.meet u).lookup id = some g → g.Deterministic := by
  apply Proofs.Formats.Compression.Lossless.Basic.meet_deterministic <;> assumption

/-- Joins do not preserve determinism: a union of two deterministic extensions need not be deterministic. -/
theorem union_not_deterministic :
    ¬ (Rel.union (α := Bytes) (fun _ p => p = []) (fun _ p => p = [0])).Deterministic := by
  apply Proofs.Formats.Compression.Lossless.Basic.union_not_deterministic <;> assumption

theorem checker_sound_mono {run : Checker} {e f : Extension} (sound : run.Sound e) (ef : e.le f) :
    run.Sound f := by
  apply Proofs.Formats.Compression.Lossless.Basic.checker_sound_mono <;> assumption

/-- A sound checker's result is decoded by the table. -/
theorem checker_decodes {t : Table Bytes Id} {id : Id} {e : Extension} {run : Checker}
    (bound : t.lookup id = some e) (sound : run.Sound e) {s p : Bytes} (ran : run s = some p) :
    t.Decodes id s p := by
  apply Proofs.Formats.Compression.Lossless.Basic.checker_decodes <;> assumption

end Silmaril.Formats.Compression.Lossless
