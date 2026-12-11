module

public import Silmaril.Logic.Lem.Core.ToHOL.Application.Defs

public section

namespace Silmaril.Logic.Lem.Core.ToHOL.Proofs

variable {S : HOL.Signature} {k : Nat}

theorem kinded_applyArgs [HOL.SigTyping S] (f : HOL.Fam S (HOL4.kind k)) (xs : Fin k → HOL.Ty S)
    (hf : HOL.Kinded f) (hx : ∀ i, HOL.Kinded (xs i)) : HOL.Kinded (applyArgs k f xs) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih _ _ (.tyApp hf (hx 0)) (fun i => hx i.succ)

variable [HOL.FamilyModel S]

theorem denote_applyArgs (f : HOL.Fam S (HOL4.kind k)) (xs : Fin k → HOL.Ty S)
    (g : (Fin k → HOL.Pointed) → HOL.Pointed) (hf : HOL.DenoteFam f = curry k g) :
    HOL.DenoteFam (applyArgs k f xs) = g (fun i => HOL.DenoteFam (xs i)) := by
  induction k with
  | zero =>
      have e : (fun i => HOL.DenoteFam (xs i)) = Fin.elim0 := funext fun i => i.elim0
      rw [e]
      exact hf
  | succ k ih =>
      let g' := fun ys => g (Fin.cases (HOL.DenoteFam (xs 0)) ys)
      have h : HOL.DenoteFam (.tyApp f (xs 0)) = curry k g' := by
        rw [HOL.DenoteFam.eq_4 (HOL4.kind k) .star (xs 0) f]
        exact congrFun hf (HOL.DenoteFam (xs 0))
      rw [applyArgs, ih _ _ g' h]
      apply congrArg g
      funext i
      cases i using Fin.cases <;> rfl

theorem denoteTy_carrier : (a : HOL.Ty S) → HOL.DenoteTy a = (HOL.DenoteFam a).carrier
  | .primFam _ => by rw [HOL.DenoteFam]; rfl
  | .boolTy => rfl
  | .tyApp .. => rfl
  | .sub a _ => by rw [HOL.DenoteFam]; exact denoteTy_carrier a
  | .arr a b => by
      rw [HOL.DenoteFam]
      exact congr (congrArg (fun (X Y : Type) => X → Y) (denoteTy_carrier a)) (denoteTy_carrier b)

end Silmaril.Logic.Lem.Core.ToHOL.Proofs
