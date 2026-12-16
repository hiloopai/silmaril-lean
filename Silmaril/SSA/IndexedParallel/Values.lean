module

public import Silmaril.SSA.IndexedParallel.Defs

public import Silmaril.SSA.Isotope.LetParIter.Substitution.Thms

/-! # Value and continuation transports for finite parallel binders -/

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
variable [Subtyping τ] [TypeModel.{u, v} τ]

/-- A flat, typed tuple in branch order. -/
abbrev Values (X : Fin k → τ) := IndexedProducts.Tuple (fun i => TyDen (X i))

/-- Decode a native result using the chosen value model, including its unit equivalence. -/
def fields : {k : Nat} → (X : Fin k → τ) → TyDen (result X) ≃ Values X
  | 0, X => TypeModel.unitEquiv.trans (Equiv.equivPUnit (Values X)).symm
  | 1, X => (Equiv.piUnique (fun i => TyDen (X i))).symm
  | _+2, X => (TypeModel.productEquiv (X 0) (result (Fin.tail X))).trans
      (((Equiv.refl _).prodCongr (fields (Fin.tail X))).trans
        (Fin.consEquiv (fun i => TyDen (X i))))

/-- Extend a bound environment in argument order, with an inverse recovering both inputs. -/
def slots : {n k : Nat} → (β : BoundCtx τ n) → (X : Fin k → τ) →
    BoundDen β × Values X ≃ BoundDen (scope β X).2
  | _, 0, β, X => Equiv.prodUnique (BoundDen β) (Values X)
  | _, _+1, β, X => ((Equiv.refl _).prodCongr (Fin.consEquiv (fun i => TyDen (X i))).symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (slots (.snoc β (X 0)) (Fin.tail X)))

/-- A single packed slot and the flat continuation scope carry exactly the same information. -/
def frame (β : BoundCtx τ n) (X : Fin k → τ) :
    BoundDen β × TyDen (result X) ≃ BoundDen (scope β X).2 :=
  ((Equiv.refl (BoundDen β)).prodCongr (fields X)).trans (slots β X)

/-- Reindex *results* by pulling fields back along the supplied bijection. -/
def permute {l : Nat} (X : Fin k → τ) (p : Fin l ≃ Fin k) :
    TyDen (result X) ≃ TyDen (result (X ∘ p)) :=
  (fields X).trans ((Equiv.piCongrLeft (fun i => TyDen (X i)) p).symm.trans (fields (X ∘ p)).symm)

theorem fields_permute {l : Nat} (X : Fin k → τ) (p : Fin l ≃ Fin k)
    (a : TyDen (result X)) (i : Fin l) :
    fields (X ∘ p) (permute X p a) i = fields X a (p i) :=
  congrFun ((fields (X ∘ p)).apply_symm_apply _) i

theorem slots_step (X : Fin (k + 1) → τ) (ρ : BoundDen β) (a : Values X) :
    slots β X (ρ, a) = slots (.snoc β (X 0)) (Fin.tail X) ((ρ, a 0), Fin.tail a) := rfl

theorem frame_step (X : Fin (k + 2) → τ) (ρ : BoundDen β) (a : TyDen (result X)) :
    frame β X (ρ, a) =
      let b := TypeModel.productEquiv (X 0) (result (Fin.tail X)) a
      frame (.snoc β (X 0)) (Fin.tail X) ((ρ, b.1), b.2) := rfl

/-- Apply the chosen pairing to computations of arbitrary value types.
No bind between branches is used. -/
def fork {m : Type v → Type v} [Monad m] (F : Elgot.ParallelPairing m) :
    {k : Nat} → (Y : Fin k → Type v) → ((i : Fin k) → m (Y i)) → m (IndexedProducts.Tuple Y)
  | 0, _, _ => pure default
  | 1, Y, a => (Equiv.piUnique Y).symm <$> a 0
  | _+2, Y, a => Fin.consEquiv Y <$> F.pair (a 0) (fork F (Fin.tail Y) (Fin.tail a))

end Silmaril.SSA.IndexedParallel
