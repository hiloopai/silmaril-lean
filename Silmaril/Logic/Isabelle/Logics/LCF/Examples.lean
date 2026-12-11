module

public import Silmaril.Logic.Isabelle.Logics.LCF.Thms
public import Silmaril.Logic.Isabelle.Logics.LCF.Quotation
import Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Examples

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF.Examples

variable {g a b : Ty}

theorem defined_bit (d : Bool) : system.derives [] (judgment (.neg (.eq (.bit d : Tm g .tr) .uu))) :=
  Proofs.Logic.Isabelle.Logics.LCF.Examples.defined_bit d g

/-- FOL discharges the non-bottom side condition before WHEN_INL fires. -/
theorem when_bit (f : Tm g (.arr .tr b)) (h : Tm g (.arr a b)) (d : Bool) :
    (logic.{0} axioms).Derives Ground.signature ∅
      (sentence (judgment (.eq (.when f h (.inl (.bit d))) (.app f (.bit d))))) :=
  (Ground.derives_empty_iff system code _).mp (mp (Law.when_inl f h (.bit d)).derives (defined_bit d))

theorem strict_left :
    (logic.{0} axioms).Derives Ground.signature ∅
      (sentence (judgment (.eq (.inl .uu : Tm g (.sum a b)) .uu))) :=
  (Ground.derives_empty_iff system code _).mp (Law.inl_strict a b).derives

def unguarded : Form .void := .eq
  (.when (.lam (.bit true)) (.lam (.bit false)) (.inl .uu : Tm .void (.sum .tr .tr)))
  (.app (.lam (.bit true)) (.uu : Tm .void .tr))

theorem guard_needed :
    ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (judgment unguarded)) :=
  fun d => Proofs.Logic.Isabelle.Logics.LCF.Examples.guard_needed
    ((Ground.derives_empty_iff system code _).mpr d)

/-- The admissibility obligation of induction is discharged for any inequality. -/
theorem order_induction (t u : Tm (.prod g a) b) (f : Tm g (.arr a a)) :
    let p := Form.less t u
    system.derives [] (judgment (.imp (p.inst .uu)
      (.imp (.all (.imp p (p.pull (.app f.up .arg)))) (p.inst (.fix f))))) :=
  mp (Law.induct (.less t u) f).derives (Law.adm_less t u).derives

/-- Every value solves the identity equation. Native FIX picks the bottom one. -/
theorem fix_identity (M : Model) (ρ : M.D g) :
    holds M (.eq (.fix (.lam .arg : Tm g (.arr a a))) .uu) ρ :=
  le_antisymm (least_FIX M ρ (a := a) (.lam .arg) .uu rfl) bot_le

/-- An unrestricted predicate on the vertical naturals can fail admissibility. -/
noncomputable def evens : Model :=
  { standard with
    pred := Function.update standard.pred (.prod .void (.param 0))
      (fun _ p => p.2 ∈ Semantics.Domain.omegaEvens) }

theorem evens_not_admissible :
    ¬ holds evens (.adm (.pred 0 : Form (.prod .void (.param 0)))) ⊥ :=
  Semantics.Domain.omegaEvens_not_chainClosed

open scoped LCF.Quotation

example : lcf%[.void | ∀x :: tr. less UU x] = Form.all (.less .uu (.arg : Tm (.prod .void .tr) .tr)) := rfl
example : lcf_term%[.void | λx :: tr y :: tr. x] = Tm.lam (.lam Tm.arg.up) := rfl
example : lcf_term%[.void | WHEN (λx :: tr. TT) (λy :: tr. FF) (INL UU)] =
    Tm.when (.lam (.bit true)) (.lam (.bit false)) (.inl .uu : Tm .void (.sum .tr .tr)) := rfl
example : lcf%[.void; f :: tr ⇒ tr := 0 | f (FIX f) = FIX f] =
    Form.eq (.app (.par 0 : Tm .void (.arr .tr .tr)) (.fix (.par 0))) (.fix (.par 0)) := rfl

theorem quoted_FIX : (logic.{0} axioms).Derives Ground.signature ∅
    (sentence (judgment lcf%[.void; f :: tr ⇒ tr := 0 | f (FIX f) = FIX f])) :=
  (Ground.derives_empty_iff system code _).mp (Law.fix_eq (.par 0 : Tm .void (.arr .tr .tr))).derives

end Silmaril.Logic.Isabelle.Logics.LCF.Examples
