module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs
public import Mathlib.Order.CompleteLatticeIntervals
import Silmaril.Proofs.Formats.Compression.Lossless.Rel

/-! Lawfulness against the relation lattice, and bounded coverage.

- Lawfulness is inherited downward; `⊥` is lawful; `⊤` is not lawful once the
  plaintext type has two elements.
- Meets: a binary or arbitrary meet is lawful when some member is (so an
  arbitrary meet needs a nonempty set; the empty meet is `⊤`).
- Joins: a join of lawful relations is lawful exactly when they are compatible.
  Conflicting relations have no lawful upper bound, so lawful relations do not
  form a lattice under inclusion (`conflicting_lawful`).
- Below a fixed lawful base `B`, `Set.Iic B` is a complete lattice of lawful
  relations.
- Coverage is monotone in the relation and antitone in the predicate; bounded
  coverage is antitone in the bound. -/

public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

/-- Lawfulness is inherited downward. -/
theorem lawful_of_le {R S : Rel α} (le : R ≤ S) (lawful : S.Lawful) : R.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.lawful_of_le <;> assumption

/-- The empty relation is lawful. -/
theorem bot_lawful : (⊥ : Rel α).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.bot_lawful

/-- The full relation is not lawful when two plaintexts differ: there is no lawful top. -/
theorem top_not_lawful [Nontrivial α] : ¬ (⊤ : Rel α).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.top_not_lawful

/-- Lawfulness with explicit binders, for callers that pass it as data. -/
theorem lawful_iff {R : Rel α} : R.Lawful ↔ ∀ stored x y, R stored x → R stored y → x = y :=
  ⟨fun h _ _ _ hx hy => h hx hy, fun h _ _ _ hx hy => h _ _ _ hx hy⟩

/-- Lawfulness is self-compatibility. -/
theorem compatible_self_iff {R : Rel α} : R.Compatible R ↔ R.Lawful := Iff.rfl

/-- Compatibility is symmetric. -/
theorem compatible_symm {R S : Rel α} (compatible : R.Compatible S) : S.Compatible R := by
  apply Proofs.Formats.Compression.Lossless.Rel.compatible_symm; assumption

/-- A meet is lawful when its left argument is. -/
theorem inf_lawful_left {R : Rel α} (S : Rel α) (lawful : R.Lawful) : (R ⊓ S).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.inf_lawful_left S; assumption

/-- A meet is lawful when its right argument is. -/
theorem inf_lawful_right (R : Rel α) {S : Rel α} (lawful : S.Lawful) : (R ⊓ S).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.inf_lawful_right R; assumption

/-- An arbitrary meet with a lawful member is lawful (the set is nonempty). -/
theorem sInf_lawful {S : Set (Rel α)} {R : Rel α} (mem : R ∈ S) (lawful : R.Lawful) :
    (sInf S).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.sInf_lawful <;> assumption

/-- Relations with a lawful common upper bound are compatible. -/
theorem compatible_of_upper {R S T : Rel α} (le : R ≤ T) (le' : S ≤ T) (lawful : T.Lawful) :
    R.Compatible S := by
  apply Proofs.Formats.Compression.Lossless.Rel.compatible_of_upper <;> assumption

/-- Conflicting relations have no lawful common upper bound. -/
theorem no_lawful_upper {R S : Rel α} (conflict : ¬ R.Compatible S) :
    ¬ ∃ T : Rel α, R ≤ T ∧ S ≤ T ∧ T.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.no_lawful_upper; assumption

/-- A join of lawful relations is lawful exactly when they are compatible. -/
theorem sup_lawful_iff {R S : Rel α} (lr : R.Lawful) (ls : S.Lawful) :
    (R ⊔ S).Lawful ↔ R.Compatible S := by
  apply Proofs.Formats.Compression.Lossless.Rel.sup_lawful_iff <;> assumption

/-- Two lawful byte relations with no lawful common upper bound. -/
theorem conflicting_lawful :
    Rel.Lawful (fun _ p => p = ([] : Bytes)) ∧ Rel.Lawful (fun _ p => p = ([0] : Bytes)) ∧
      ¬ ∃ T : Rel Bytes, (fun _ p => p = []) ≤ T ∧ (fun _ p => p = [0]) ≤ T ∧ T.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.conflicting_lawful

/-- A join of pairwise compatible relations is lawful. -/
theorem sSup_lawful {S : Set (Rel α)} (pairwise : ∀ R ∈ S, ∀ T ∈ S, R.Compatible T) :
    (sSup S).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.sSup_lawful; assumption

/-- Below a lawful base, every element of the complete lattice `Set.Iic B` is lawful. -/
theorem lawful_below {B : Rel α} (lawful : B.Lawful) (R : Set.Iic B) : R.1.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Rel.lawful_below; assumption

/-- Coverage is monotone in the relation and antitone in the predicate. -/
theorem covers_mono {R S : Rel α} {P Q : α → Prop} (le : R ≤ S) (imp : ∀ x, Q x → P x)
    (covers : R.Covers P) : S.Covers Q := by
  apply Proofs.Formats.Compression.Lossless.Rel.covers_mono <;> assumption

/-- Bounded coverage is antitone in the bound. -/
theorem encodableWithin_anti {R : Rel α} {size : α → Nat} {M N : Nat} (le : M ≤ N)
    (encodable : R.EncodableWithin size N) : R.EncodableWithin size M := by
  apply Proofs.Formats.Compression.Lossless.Rel.encodableWithin_anti <;> assumption

end Silmaril.Formats.Compression.Lossless
