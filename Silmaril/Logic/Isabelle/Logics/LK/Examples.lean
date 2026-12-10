module

import Silmaril.Logic.Isabelle.Logics.LK.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.LK

open LK0.FirstOrder (seq claim)

example {k} (p : LK0.Formula (k + 1)) :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq [] [.all p] [.ex p])) :=
  (Ground.derives_empty_iff system code _).mp (of_lk0 (LK0.all_ex p))

example {k} (a : LK0.Term k) :
    (logic.{0} axioms).Derives Ground.signature ∅
      (sentence (claim [] (.termEq (.the (.eq (.var 0) a.shift)) a))) :=
  (Ground.derives_empty_iff system code _).mp (of_lk0 (LK0.unique_description a))

example : ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence Boundary.capture) :=
  fun h => Boundary.cannot_capture ((Ground.derives_empty_iff system code _).mpr h)

example : ¬ ((rooms.{0} axioms).obj Ground.signature).Sat (expand (Boundary.model true))
    (sentence Boundary.capture) :=
  fun h => Boundary.invalid_capture ((sat_expand _ _).mp h)

example : LK0.axioms < axioms := lk0_lt

/-- The two existential conclusions are alternatives. -/
example {k} (p q : LK0.Formula (k + 1)) (hp : LK0.Native.ordinary p) (hq : LK0.Native.ordinary q) :
    (logic.{0} axioms).Derives Ground.signature ∅
      (sentence (seq [] [.all (.disj p q)] [.ex p, .ex q])) := by
  apply (pure_iff_valid _ _ (by simp [LK0.Native.ordinary_assertion, LK0.Native.ordinary, hp, hq])).mpr
  intro M ρ _ hs
  obtain ⟨x⟩ := M.nonempty
  rcases hs _ (.head _) x with h | h
  · exact ⟨.ex p, .head _, x, h⟩
  · exact ⟨.ex q, .tail _ (.head _), x, h⟩

/-- Refutation really does have an empty succedent. -/
example : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (seq (k := 0) [] [.all (.neg (.eq (.var 0) (.var 0)))] [])) := by
  apply (pure_iff_valid _ _ (by simp [LK0.Native.ordinary_assertion, LK0.Native.ordinary])).mpr
  exact fun M _ _ hs => (hs _ (.head _) M.nonempty.some rfl).elim

open LK0.Native in
example : system.derives [judgment atZero] (judgment atOne) ∧
    ¬ (Consequence.FirstOrder.ND.system LK0.signature).derives [atZero] atOne :=
  ⟨of_lk0 shift_external, scope_obstruction⟩

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``derives_iff, ``fragmentIso, ``firstOrderIso, ``UFOLImage.iso, ``of_nd,
      ``nd_iff_pure, ``fol_iff_pure, ``pure_iff_readSequent, ``lk0_iff_pure, ``pure_iff_valid,
      ``LK0.Native.scope_obstruction, ``Agreement.nd_iff_pure, ``lk0_lt, ``LK0.all_ex, ``LK0.unique_description, ``LK0.equality_symmetry] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.LK
