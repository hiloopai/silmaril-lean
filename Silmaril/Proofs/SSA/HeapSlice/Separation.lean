module

public import Silmaril.SSA.HeapSlice.Separation.Defs

public section

namespace Silmaril.SSA.HeapSlice.Proofs

open _root_.SSA.Nom CategoryTheory

variable {A W : Type} [Nominal A W] {R : Split A W} (M : R.Monoid) (P Q S : Assertion A W)
include M

theorem star_assoc : R.star (R.star P Q) S = R.star P (R.star Q S) := by
  apply Predicate.ext
  intro w
  simp only [R.star_iff]
  constructor
  · rintro ⟨ab, c, ⟨a, b, p, q, j⟩, s, k⟩
    obtain ⟨bc, l, m⟩ := M.assoc j k
    exact ⟨a, bc, p, ⟨b, c, q, s, l⟩, m⟩
  · rintro ⟨a, bc, p, ⟨b, c, q, s, j⟩, k⟩
    obtain ⟨ab, l, m⟩ := M.assoc (M.comm j) (M.comm k)
    exact ⟨ab, c, ⟨a, b, p, q, M.comm l⟩, s, M.comm m⟩

theorem no_fiberwise_star (w : W) (hw : w ≠ M.emp) :
    ¬∃ op : product (omega A W) (omega A W) ⟶ omega A W, ∀ P Q : Assertion A W,
      lift _ _ (characteristic P) (characteristic Q) ≫ op = characteristic (R.star P Q) := by
  classical
  rintro ⟨op, k⟩
  let noneP : Assertion A W := ⟨fun _ => False, fun _ _ h => h⟩
  let allP : Assertion A W := ⟨fun _ => True, fun _ _ h => h⟩
  have atW : characteristic M.empty w = characteristic noneP w := by
    simp [characteristic, Split.Monoid.empty, noneP, hw]
  have inputs : lift _ _ (characteristic M.empty) (characteristic allP) w =
      lift _ _ (characteristic noneP) (characteristic allP) w := Split.Pair.ext atW rfl
  have output := (congr_apply (k M.empty allP) w).symm.trans
    ((congrArg op inputs).trans (congr_apply (k noneP allP) w))
  have yes : R.star M.empty allP w := (R.star_iff ..).mpr ⟨M.emp, w, rfl, trivial, M.comm (M.unit w)⟩
  have no : ¬R.star noneP allP w := by
    intro h; obtain ⟨_, _, hf, _⟩ := (R.star_iff ..).mp h
    exact hf
  have bits := congrArg Prod.snd output
  simp [characteristic, yes, no] at bits

end Silmaril.SSA.HeapSlice.Proofs
