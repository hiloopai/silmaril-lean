module

public import Silmaril.Logic.Lem.Library.Word.Defs
public import Mathlib.SetTheory.Cardinal.Finite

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

theorem Profile.lookup_some {P : Profile} {name : String} {n : Nat} (h : P.lookup name = some n) :
    name = "ty" ++ toString n ∧ 0 < n ∧ P.admits n = true := by
  simp [Profile.lookup, Option.bind_eq_some_iff] at h
  grind

theorem Profile.index_width {P : Profile} {name : String} {n : Nat} (h : P.lookup name = some n) :
    P.width (index n) = n := P.size n (P.lookup_some h).2.1 (P.lookup_some h).2.2

theorem mword_carrier (P : Profile) (D : TypeModel) {n} (a : Ty n) (δ : TyEnv n) :
    letI := P.types D
    Val δ (mword a) = BitVec (P.width (a.denote δ)) := rfl

theorem Profile.index_denote {P : Profile} (D : TypeModel) {name : String} {n k : Nat}
    (h : P.lookup name = some n) (δ : TyEnv k) :
    letI := P.types D
    (indexTy name).denote δ = index n := by
  change (P.extend D).interpret ⟨["Machine_word"], name, 0, 0⟩ _ _ = index n
  change (match P.lookup name with
    | some k => fun _ _ => index k
    | none => D.interpret ⟨["Machine_word"], name, 0, 0⟩) _ _ = index n
  rw [h]

theorem Profile.word_width {P : Profile} (D : TypeModel) {name : String} {n k : Nat}
    (h : P.lookup name = some n) (δ : TyEnv k) :
    @Val _ (P.types D) δ (mword (indexTy name)) = BitVec n := by
  rw [mword_carrier, P.index_denote D h, P.index_width h]

end Silmaril.Logic.Lem.Library.Word
