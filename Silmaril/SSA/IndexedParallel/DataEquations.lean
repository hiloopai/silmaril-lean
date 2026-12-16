module

public import Silmaril.SSA.IndexedParallel.Institution
import Silmaril.Proofs.SSA.IndexedParallel.DataEquations

/-! # Projections, selected branches and the parallel binder as equations -/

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

variable {p : Profile}

theorem eval_get (M : Model P) (s : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : Term p P Γ β (result X)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (Term.get s X i a).eval M γ ρ = (fun x => fields X x i) <$> a.eval M γ ρ :=
  Proofs.eval_get M s X i a γ ρ

theorem eval_get_tuple (M : Model P) (s t : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : (j : Fin k) → Term p P Γ β (X j)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (Term.get s X i (.tuple t X a)).eval M γ ρ =
      (fun xs => xs i) <$> IndexedProducts.sequence (fun j => (a j).eval M γ ρ) :=
  Proofs.eval_get_tuple M s t X i a γ ρ

theorem sat_switch_eta (M : Model P) (s t : Spelling p k) (X : Fin k → τ)
    (a : Term p P Γ β (choice X)) :
    ((institution ν p).obj P).Sat M
      ((Term.switch s X a (fun i => .tag t X i (.bv 0))).equate a) :=
  Proofs.sat_switch_eta M s t X a

theorem sat_letTuple_par (M : Model P) (s t : Spelling p k) (X : Fin k → τ)
    (a : (i : Fin k) → Term p P Γ β (X i)) (b : Term p P Γ (scope β X).2 B) :
    ((institution ν p).obj P).Sat M
      ((Term.letTuple s X (.par t X a) b).equate (.bindPar t X a b)) :=
  Proofs.sat_letTuple_par M s t X a b

/-- Eliminate a known tag. Preserve the payload computation, even for an effectful argument. -/
theorem sat_switch_tag (M : Model P) (s t : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : Term p P Γ β (X i)) (b : (j : Fin k) → Term p P Γ (.snoc β (X j)) B) :
    ((institution ν p).obj P).Sat M
      ((Term.switch s X (.tag t X i a) b).equate (.let₁ a (b i))) :=
  fun γ ρ => eval_dispatch_tag M X i a.expand (fun j => (b j).expand) γ ρ

/-- Serializing the parallel tuple is sound when all expanded fields are pure. -/
theorem sat_par_tuple (M : Model P) (s t : Spelling p k) (X : Fin k → τ)
    (a : (i : Fin k) → Term p P Γ β (X i)) (h : ∀ i, Parallel.Pure (⊥ : ε) (a i).expand.term) :
    ((institution ν p).obj P).Sat M ((Term.par s X a).equate (.tuple t X a)) :=
  satisfaction_of_equiv M _ (gather_serial _ X (fun i => (a i).expand) h)

/-- Split once and repack the bound values without rerunning the scrutinee. -/
theorem sat_tuple_eta (M : Model P) (s t : Spelling p k) (X : Fin k → τ)
    (a : Term p P Γ β (result X)) :
    ((institution ν p).obj P).Sat M
      ((Term.letTuple s X a (.tuple t X (Term.slot β X))).equate a) :=
  Proofs.sat_tuple_eta M s t X a

end Silmaril.SSA.IndexedParallel
