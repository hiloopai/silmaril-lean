module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs
public import Mathlib.Order.CompleteLatticeIntervals

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Rel

open Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

theorem lawful_of_le {R S : Rel α} (le : R ≤ S) (lawful : S.Lawful) : R.Lawful :=
  fun h h' => lawful (le _ _ h) (le _ _ h')

theorem bot_lawful : (⊥ : Rel α).Lawful := fun h _ => h.elim

theorem top_not_lawful [Nontrivial α] : ¬ (⊤ : Rel α).Lawful := by
  intro lawful
  obtain ⟨x, y, ne⟩ := exists_pair_ne α
  exact ne (lawful (x := x) (y := y) (stored := []) trivial trivial)

theorem compatible_self_iff {R : Rel α} : R.Compatible R ↔ R.Lawful := Iff.rfl

theorem compatible_symm {R S : Rel α} (compatible : R.Compatible S) : S.Compatible R :=
  fun h h' => (compatible h' h).symm

theorem compatible_of_upper {R S T : Rel α} (le : R ≤ T) (le' : S ≤ T) (lawful : T.Lawful) :
    R.Compatible S :=
  fun h h' => lawful (le _ _ h) (le' _ _ h')

theorem no_lawful_upper {R S : Rel α} (conflict : ¬ R.Compatible S) :
    ¬ ∃ T : Rel α, R ≤ T ∧ S ≤ T ∧ T.Lawful := by
  rintro ⟨T, le, le', lawful⟩
  exact conflict (compatible_of_upper le le' lawful)

theorem sup_lawful_iff {R S : Rel α} (lr : R.Lawful) (ls : S.Lawful) :
    (R ⊔ S).Lawful ↔ R.Compatible S := by
  constructor
  · intro lawful
    exact compatible_of_upper le_sup_left le_sup_right lawful
  · intro compatible x y stored h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact lr h h'
    · exact compatible h h'
    · exact (compatible h' h).symm
    · exact ls h h'

theorem conflicting_lawful :
    Rel.Lawful (fun _ p => p = ([] : Bytes)) ∧ Rel.Lawful (fun _ p => p = ([0] : Bytes)) ∧
      ¬ ∃ T : Rel Bytes, (fun _ p => p = []) ≤ T ∧ (fun _ p => p = [0]) ≤ T ∧ T.Lawful := by
  refine ⟨fun (h : _ = _) (h' : _ = _) => h.trans h'.symm,
    fun (h : _ = _) (h' : _ = _) => h.trans h'.symm, no_lawful_upper ?_⟩
  intro compatible
  have := compatible (x := []) (y := [0]) (stored := []) rfl rfl
  simp at this

theorem sSup_lawful {S : Set (Rel α)} (pairwise : ∀ R ∈ S, ∀ T ∈ S, R.Compatible T) :
    (sSup S).Lawful := by
  intro x y stored h h'
  simp only [sSup_apply, iSup_apply, iSup_Prop_eq, Subtype.exists, exists_prop] at h h'
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨T, hT, h'⟩ := h'
  exact pairwise R hR T hT h h'

theorem covers_mono {R S : Rel α} {P Q : α → Prop} (le : R ≤ S) (imp : ∀ x, Q x → P x)
    (covers : R.Covers P) : S.Covers Q := by
  intro x q
  obtain ⟨stored, h⟩ := covers x (imp x q)
  exact ⟨stored, le _ _ h⟩

theorem encodableWithin_anti {R : Rel α} {size : α → Nat} {M N : Nat} (le : M ≤ N)
    (encodable : R.EncodableWithin size N) : R.EncodableWithin size M :=
  covers_mono (le_refl R) (fun _ h => Nat.le_trans h le) encodable

theorem inf_lawful_left {R : Rel α} (S : Rel α) (lawful : R.Lawful) : (R ⊓ S).Lawful :=
  lawful_of_le inf_le_left lawful

theorem inf_lawful_right (R : Rel α) {S : Rel α} (lawful : S.Lawful) : (R ⊓ S).Lawful :=
  lawful_of_le inf_le_right lawful

theorem sInf_lawful {S : Set (Rel α)} {R : Rel α} (mem : R ∈ S) (lawful : R.Lawful) :
    (sInf S).Lawful :=
  lawful_of_le (sInf_le mem) lawful

theorem lawful_below {B : Rel α} (lawful : B.Lawful) (R : Set.Iic B) : R.1.Lawful :=
  lawful_of_le R.2 lawful

end Silmaril.Proofs.Formats.Compression.Lossless.Rel
