module

public import Silmaril.Logic.Lem.Library.Word.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Silmaril.Proofs.Logic.Lem.Library.Word.Dimension

@[expose] public section

namespace Silmaril.Logic.Lem.Library.Word

open Core

/-- HOL4's dimindex on a nonempty pointed carrier. Infinite types have dimension 1. -/
noncomputable def dimindex : Profile where
  width a := max 1 (Nat.card a.carrier)
  positive _ := by omega
  admits _ := true
  size n pos _ := by simp [index, max_eq_right (show 1 ≤ n from pos)]

theorem dimindex_finite (a : HOL.Pointed) [Finite a.carrier] :
    dimindex.width a = Nat.card a.carrier := by
  let : Nonempty a.carrier := ⟨a.point⟩
  exact max_eq_right Nat.card_pos

theorem dimindex_infinite (a : HOL.Pointed) [Infinite a.carrier] : dimindex.width a = 1 := by
  simp [dimindex]

theorem mem_widths (n : Nat) : n ∈ widths ↔ 0 < n ∧ (n ≤ 257 ∨ n ∈ extraWidths) :=
  Proofs.in_widths n

/-- Exact recognition of a release name, with no assumptions about
the length, contents or decimal formatting of the input string. -/
theorem Profile.lookup_iff (P : Profile) (name : String) (n : Nat) :
    P.lookup name = some n ↔ name = "ty" ++ toString n ∧ n ∈ widths ∧ P.admits n = true :=
  Proofs.lookup_iff P name n

theorem dimindex_lookup {n} (h : n ∈ widths) : dimindex.lookup ("ty" ++ toString n) = some n :=
  (dimindex.lookup_iff _ _).2 ⟨rfl, h, rfl⟩

theorem Profile.lookup_some {P : Profile} {name : String} {n : Nat} (h : P.lookup name = some n) :
    name = "ty" ++ toString n ∧ 0 < n ∧ P.admits n = true := by
  obtain ⟨e, hw, ha⟩ := (P.lookup_iff _ _).mp h
  exact ⟨e, ((mem_widths n).mp hw).1, ha⟩

theorem Profile.index_width {P : Profile} {name : String} {n : Nat} (h : P.lookup name = some n) :
    P.width (index n) = n := P.size n (P.lookup_some h).2.1 (P.lookup_some h).2.2

theorem mword_carrier (P : Profile) (D : TypeModel) {n} (a : Ty n) (δ : TyEnv n) :
    letI := P.types D
    Val δ (mword a) = BitVec (P.width (a.denote δ)) := rfl

theorem Profile.index_denote {P : Profile} (D : TypeModel) {name : String} {n k : Nat}
    (h : P.lookup name = some n) (δ : TyEnv k) :
    letI := P.types D
    (indexTy name).denote δ = index n := by
  change (P.types D).interpret (Scalar.head ["Machine_word"] name) _ _ = index n
  rw [P.index_operator D name n h]

theorem Profile.word_width {P : Profile} (D : TypeModel) {name : String} {n k : Nat}
    (h : P.lookup name = some n) (δ : TyEnv k) :
    @Val _ (P.types D) δ (mword (indexTy name)) = BitVec n := by
  rw [mword_carrier, P.index_denote D h, P.index_width h]

/-- All 312 named types have the indicated width in the same model. -/
theorem dimindex_word_width (D : TypeModel) {n k} (h : n ∈ widths) (δ : TyEnv k) :
    @Val _ (dimindex.types D) δ (mword (indexTy ("ty" ++ toString n))) = BitVec n :=
  dimindex.word_width D (dimindex_lookup h) δ

end Silmaril.Logic.Lem.Library.Word
