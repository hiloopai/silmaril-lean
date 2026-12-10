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

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``derives_iff, ``fragmentIso, ``firstOrderIso, ``UFOLImage.iso, ``of_nd,
      ``Agreement.nd_iff_pure, ``lk0_lt, ``LK0.all_ex, ``LK0.unique_description, ``LK0.equality_symmetry] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.LK
