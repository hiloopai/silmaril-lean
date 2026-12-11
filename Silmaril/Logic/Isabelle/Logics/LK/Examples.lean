module

import Silmaril.Logic.Isabelle.Logics.LK.Thms
import Silmaril.Logic.Isabelle.Logics.LK0.Quotation.Defs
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

open scoped LK0.Quotation

example {k} (a : LK0.Term k) :
    isa_lk_term%[k | THE x :: i. x = ‹a›] = .the (.eq (.var 0) a.shift) := rfl

example {k} (a : LK0.Term k) :
    isa_lk%[k | ∀ x :: i. (THE y :: i. y = x) = ‹a›] =
      .all (.eq (.the (.eq (.var 0) (.var 1))) a.shift) := rfl

example (p : LK0.Formula 1) (a b : LK0.Term 1) :
    isa_lk_term%[1 | if ‹p› then ‹a› else ‹b›] = LK0.Expr.cond p a b := rfl

example (g : List (LK0.Formula 0)) :
    isa_lk_seq%[0 | True, $g, False ⊢ False, True] =
      seq [] ((LK0.ops _).top :: (g ++ [.bot])) [.bot, (LK0.ops _).top] := rfl

example : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence isa_lk_seq%[0 | ∀ x :: i. x = x ⊢ ∃ y :: i. y = y]) :=
  (Ground.derives_empty_iff system code _).mp (of_lk0 (LK0.all_ex _))

example : (∀ M, sat M Description.equation) ∧
    ¬ (logic.{0} axioms).Derives Ground.signature ∅
      (sentence isa_lk_seq%[0 | ⊢ (THE x :: i. False) = (THE y :: i. True)]) :=
  ⟨Description.fixed_valid, Description.unprovable⟩

#check_failure isa_lk%[0 | ∀ x :: bool. x = x]
#check_failure isa_lk%[0 | ∀ x :: i. x x = x]
#check_failure isa_lk%[0 | ‹fun _ : Nat => (LK0.Expr.bot : LK0.Formula 0)› ‹7›]
#check_failure isa_lk%[0 | True ⟹ True]
#guard_msgs (drop info) in
#check_failure isa_lk_term%[0 | THE x :: i. x]

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``derives_iff, ``fragmentIso, ``firstOrderIso, ``UFOLImage.iso, ``of_nd,
      ``nd_iff_pure, ``fol_iff_pure, ``pure_iff_readSequent, ``lk0_iff_pure, ``pure_iff_valid,
      ``Description.unprovable, ``Description.outside_fixed_image, ``Description.iso,
      ``Description.pure_iff_valid, ``LK0.Expr.interpret_cond, ``LK0.Native.interpret_eq_eval,
      ``LK0.Native.scope_obstruction, ``Agreement.nd_iff_pure, ``lk0_lt, ``LK0.all_ex,
      ``LK0.unique_description, ``LK0.equality_symmetry] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.LK
