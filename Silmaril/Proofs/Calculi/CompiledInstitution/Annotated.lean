module

public import Silmaril.Calculi.CompiledInstitution.Thms

public section
namespace Silmaril.SSA.CompiledInstitution.Proofs
open _root_.SSA (Sig Eff Ctx Tm)
open Calculi.SSABridge

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

private theorem var_inj (x y : _root_.SSA.Var Γ A) (h : index x = index y) : x = y := by
  induction x with
  | z => cases y <;> first | rfl | cases congrArg Fin.val h
  | s x ih =>
    cases y with
    | z => cases congrArg Fin.val h
    | s y => exact congrArg _ (ih y (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))

private theorem type_inj {A B : S.Ty} (h : typeCode A = typeCode B) : A = B := by
  simpa using congrArg sourceType h

theorem derivation_inj {B : S.Ty} (a : Tm S ε Γ A) (b : Tm S ε Γ B) (h : A = B)
    (spelled : toIter a = toIter b) (hd : HEq (derivation a) (derivation b)) :
    HEq a b := by
  induction a generalizing B <;> cases b <;> simp only [toIter, reduceCtorEq] at spelled
  case var.var => cases h; cases var_inj _ _ (Isotope.LetIter.LocallyNameless.Tm.bv.inj spelled); rfl
  all_goals first | rfl | (simp only [derivation] at hd; grind only [type_inj])

end Silmaril.SSA.CompiledInstitution.Proofs
