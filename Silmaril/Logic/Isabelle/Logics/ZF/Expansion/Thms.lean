module

public import Silmaril.Logic.Isabelle.Logics.ZF.Expansion.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Expansion.Basic

/-! # Replacement predicates evaluate in the final expanded structure -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

open FOL (Term Formula eval holds)
variable {M : Type*} [Membership M M] (A : Algebra M) {k l : ℕ}

theorem symbol_injective : Function.Injective (@symbol k) :=
  Proofs.Logic.Isabelle.Logics.ZF.Expansion.symbol_injective

theorem bound_lt_symbol (P : Formula k) : bound P < symbol P :=
  Proofs.Logic.Isabelle.Logics.ZF.Expansion.bound_lt_symbol P

theorem eval_primReplace (η : Fin k → M) (a : Term k) (P : Formula (l + 2))
    (σ : Fin l → Term k) :
    eval (model A) η (primReplace a P σ) = A.image (eval (model A) η a)
      (fun x y => holds (model A) (Fin.cons y (Fin.cons x (fun i => eval (model A) η (σ i)))) P) :=
  Proofs.Logic.Isabelle.Logics.ZF.Expansion.eval_primReplace A η a P σ

end Silmaril.Logic.Isabelle.Logics.ZF
