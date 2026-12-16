module

public import Silmaril.SSA.IndexedParallel.Institution
import Silmaril.Proofs.SSA.IndexedParallel.Scope

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

namespace Proofs
variable {p : Profile}

theorem eval_get (M : Model P) (s : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : Term p P Γ β (result X)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (Term.get s X i a).eval M γ ρ = (fun x => fields X x i) <$> a.eval M γ ρ := by
  rw [Term.eval_expand, Term.expand_get, eval_letTuple, ← Term.eval_expand, ← bind_pure_comp]
  exact congrArg (a.eval M γ ρ >>= ·) (funext fun x => eval_field M X i γ ρ (fields X x))

theorem eval_get_tuple (M : Model P) (s t : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : (j : Fin k) → Term p P Γ β (X j)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (Term.get s X i (.tuple t X a)).eval M γ ρ =
      (fun xs => xs i) <$> IndexedProducts.sequence (fun j => (a j).eval M γ ρ) := by
  rw [eval_get, Term.eval, Functor.map_map]
  simp only [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem sat_switch_eta (M : Model P) (s t : Spelling p k) (X : Fin k → τ)
    (a : Term p P Γ β (choice X)) :
    ((institution ν p).obj P).Sat M
      ((Term.switch s X a (fun i => .tag t X i (.bv 0))).equate a) := by
  rw [sat_equate]
  intro γ ρ
  simp only [Term.eval, pure_bind]
  change (a.eval M γ ρ >>= fun v => pure ((variants X).symm (variants X v))) = _
  simp only [Equiv.symm_apply_apply, bind_pure]

theorem sat_letTuple_par (M : Model P) (s t : Spelling p k) (X : Fin k → τ)
    (a : (i : Fin k) → Term p P Γ β (X i)) (b : Term p P Γ (scope β X).2 B) :
    ((institution ν p).obj P).Sat M
      ((Term.letTuple s X (.par t X a) b).equate (.bindPar t X a b)) := by
  intro γ ρ
  change M.eval (letTuple X (gather X (fun i => (a i).expand)) b.expand) γ ρ =
    M.eval (letPar X (fun i => (a i).expand) b.expand) γ ρ
  exact (eval_letTuple M X _ _ γ ρ).trans (eval_letPar M X _ _ γ ρ).symm

theorem sat_tuple_eta (M : Model P) (s t : Spelling p k) (X : Fin k → τ)
    (a : Term p P Γ β (result X)) :
    ((institution ν p).obj P).Sat M
      ((Term.letTuple s X a (.tuple t X (Term.slot β X))).equate a) := by
  rw [sat_equate]
  intro γ ρ
  simp only [Term.eval_expand, Term.expand, Term.expand_slot, eval_letTuple]
  refine Eq.trans ?_ (bind_pure (M.eval a.expand γ ρ))
  apply congrArg (M.eval a.expand γ ρ >>= ·)
  funext v
  change M.eval (serial X (field β X)) γ (slots β X (ρ, fields X v)) = _
  rw [eval_serial_pure M X _ _ _ (fields X v) (fun i => eval_field M X i γ ρ (fields X v)),
    (fields X).symm_apply_apply]

end Proofs
end Silmaril.SSA.IndexedParallel
