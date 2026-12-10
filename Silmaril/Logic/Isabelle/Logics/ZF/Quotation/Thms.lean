module

public import Silmaril.Logic.Isabelle.Logics.ZF.Quotation.Defs
public import Silmaril.Logic.Isabelle.Logics.ZF.Examples
public import Silmaril.Logic.Isabelle.Logics.ZF.EmptySet
public import Silmaril.Logic.Isabelle.Logics.IFOL.Thms

/-! # Structural quotations, capture avoidance and Pure proofs -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

open scoped FOL.Quotation ZF.Quotation

theorem quote_shadow : isa_fol%[0 | ∀ x :: i. ∃ x :: i. x = x] =
    .all (.ex (.eq (.var 0) (.var 0))) := rfl

theorem quote_splice {k} (t : FOL.Term k) (p : FOL.Formula k) :
    isa_fol%[k | ∀ x :: i. ∃ y :: i. ‹p› ⟶ ‹t› = x] =
      .all (.ex (.imp p.shift.shift (.eq t.shift.shift (.var 1)))) := rfl

theorem quote_infinity {k} :
    isa_zf%[k | 0 ∈ Inf ∧ (∀ x :: i. x ∈ Inf ⟶ succ x ∈ Inf)] = infinity := rfl

theorem pure_all_ex :
    (Isabelle.logic.{0} IFOL.axioms).Derives Ground.signature ∅
      (FOL.sentence ⟨0, [], isa_fol%[0 | ∀ x :: i. ∃ y :: i. x = y]⟩) :=
  (Ground.derives_empty_iff IFOL.system FOL.code _).1 IFOL.all_ex_eq

theorem pure_inhabited_infinite :
    (Isabelle.logic.{0} axioms).Derives Ground.signature ∅
      (FOL.sentence ⟨0, [], isa_zf%[0 | ∃ x :: i. mem x Inf]⟩) :=
  (Ground.derives_empty_iff system FOL.code _).1 inhabited_infinite

theorem pure_emptySet :
    (Isabelle.logic.{0} axioms).Derives Ground.signature ∅
      (FOL.sentence ⟨0, [], isa_zf%[0 | ∃ x :: i. ∀ y :: i. ¬ (y ∈ x)]⟩) :=
  (Ground.derives_empty_iff system FOL.code _).1 native_emptySet

end Silmaril.Logic.Isabelle.Logics.ZF
