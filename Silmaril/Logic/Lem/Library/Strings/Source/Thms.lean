module

public import Silmaril.Logic.Lem.Library.Strings.Source.Defs
public import Silmaril.Logic.Lem.Shallow.Thms
public import Silmaril.Logic.Lem.Library.Strings.Pattern.Defs
import all Silmaril.Logic.Lem.Library.Strings.Source.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Source.Append

/-! # Case analysis and constructor meanings recovered from the parsed definitions -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.Source
open Core Shallow
set_option maxRecDepth 40000

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

/-- The imported list operator runs its original recursive body. -/
theorem append_eq (s r : List UInt8) : append t on s r = s ++ r :=
  Proofs.append_eq t on s r

theorem empty_eq : (emptyRef t on).apply Fin.elim0 = ([] : List UInt8) := by
  rcases on with rfl | rfl <;> lem_rfl

theorem cons_eq (c : UInt8) (s : List UInt8) : (consRef t on).apply Fin.elim0 c s = c :: s := by
  rcases on with rfl | rfl <;> lem_rfl

theorem case_eq (δ : TyEnv 1) (s : List UInt8) (z : (δ 0).carrier) (f : UInt8 → List UInt8 → (δ 0).carrier) :
    (caseRef t on).apply δ s z f = List.casesOn s z f := by
  rcases on with rfl | rfl <;> cases s <;> lem_rfl

/-- The verified pattern values agree with both selections of the source constructors,
even in another frame or at a different outer type assignment. -/
theorem pattern_agreement {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
    (k : Patterns.Kit base M) {n} (δ : TyEnv n) (p : UInt8 × List UInt8) :
    letI := Scalar.types base
    k.empty.value M δ = (emptyRef t on).apply Fin.elim0 ∧
    k.make.value M δ p = (consRef t on).apply Fin.elim0 p.1 p.2 :=
  ⟨(k.empty_eval δ).trans (empty_eq t on).symm,
   (k.make_eval δ p).trans (cons_eq t on p.1 p.2).symm⟩

end Silmaril.Logic.Lem.Library.Strings.Source
