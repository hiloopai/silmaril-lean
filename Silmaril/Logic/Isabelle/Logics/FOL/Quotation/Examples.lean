module

public import Silmaril.Logic.Isabelle.Logics.FOL.Quotation.Defs
public import Silmaril.Logic.Isabelle.Logics.IFOL.Thms
meta import Lean.Util.CollectAxioms

/-! # Quantifier order in the ground presentation of Isabelle/FOL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL.Quotation.Examples

open Institution.Examples
open scoped FOL.Quotation

universe u

def pointwise : FOL.Seq := ⟨0, [], isa_fol%[0 | ∀x :: i. ∃y :: i. x = y]⟩

def uniform : FOL.Seq := ⟨0, [], isa_fol%[0 | ∃y :: i. ∀x :: i. y = x]⟩

/-- The IFOL tree takes x itself as the witness. Lift it first into FOL,
then through the exact ground encoding of complete sequents. -/
theorem pointwise_provable :
    (Isabelle.logic.{0} FOL.axioms).Derives Ground.signature ∅ (FOL.sentence pointwise) :=
  (Ground.derives_empty_iff FOL.system FOL.code pointwise).mp (IFOL.toFOL.derives IFOL.all_ex_eq)

/-- The converse of the ground comparison preserves the two-element counterexample. -/
theorem uniform_unprovable :
    ¬ (Isabelle.logic.{0} FOL.axioms).Derives Ground.signature ∅ (FOL.sentence uniform) :=
  fun d => IFOL.not_ex_all_eq ((Ground.derives_empty_iff FOL.system FOL.code uniform).mpr d)

private theorem uniform_valid_iff (M : FOL.Model) : uniform.ValidIn M ↔ Subsingleton M.carrier :=
  ⟨fun h => let ⟨_, hy⟩ := h Fin.elim0 (fun _ hP => (List.not_mem_nil hP).elim)
            ⟨fun a b => (hy a).symm.trans (hy b)⟩,
   fun h _ _ => M.nonempty.elim fun y => ⟨y, fun x => h.elim y x⟩⟩

/-- A common witness exists exactly in one-element ordinary structures. -/
theorem uniform_sat_iff (N : UFOL.Structure FOL.signature) :
    ((Isabelle.rooms.{u} FOL.axioms).obj Ground.signature).Sat (FOL.expandUFOL N)
      (FOL.sentence uniform) ↔ Subsingleton N.carrier :=
  (FOL.sat_expandUFOL N uniform).trans
    ((FOL.validIn_toUFOL N uniform).trans (uniform_valid_iff (FOL.models N)))

example {k} (t : FOL.Term k) (P : Formula k) :
    isa_fol%[k | ∀x :: i. ∃x :: i. x ≠ ‹t› ∧ ‹P›] =
      .all (.ex (.conj (.neg (.eq (.var 0) t.shift.shift)) P.shift.shift)) := rfl

example : isa_fol%[0 | ∀x y :: i. ¬x = y ∨ False ⟶ True ⟷ x = x] =
    .all (.all (.imp (.disj (.neg (.eq (.var 1) (.var 0))) .bot)
      (.iff (.imp .bot .bot) (.eq (.var 1) (.var 1))))) := rfl

#check_failure isa_fol%[0 | ∀x :: bool. x = x]
#check_failure isa_fol%[0 | ∀f :: i ⇒ i. f = f]
#check_failure isa_fol%[0 | ∀x :: (#0). x = x]
#check_failure isa_fol%[0 | λx :: i. x]
#check_failure isa_fol%[0 | ∀x :: i. x x = x]
#check_failure isa_fol%[0 | ‹fun _ : Nat => (Formula.bot : Formula 0)› ‹7›]
#check_failure isa_fol%[0 | if True then False else True]
#check_failure isa_fol%[0 | True ⟹ True]
#check_failure isa_fol%[0 | True ≡ True]
#check_failure isa_fol%[0 | PROP 0]
#check_failure isa_fol%[0 | x = x]
#guard_msgs (drop info) in
#check_failure isa_fol%[0 | ∀x :: i. x ∧ True]
#guard_msgs (drop info) in
#check_failure isa_fol%[0 | True = False]
#guard_msgs (drop info) in
#check_failure isa_fol%[0 | ∀x :: i. ‹(Formula.bot : Formula 1)›]

run_elab do
  for name in [``pointwise_provable, ``uniform_unprovable, ``uniform_sat_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.FOL.Quotation.Examples
