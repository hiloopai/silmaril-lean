module

public import Silmaril.SSA.IndexedLambdaSSA.Institution.Observations
public import Silmaril.SSA.MLIR.SCF.LetIter.Thms

/-! # The MLIR SCF region view with unrestricted positional LetIter bodies -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.SCF

open Silmaril.Isotope
open Silmaril.Isotope.Institution.Observational
open Silmaril.Isotope.Morphism
open Silmaril.MLIR.SCF.LetIter (RegionLoop)
open LetIter.LocallyNameless (Tm)

universe u v w

variable {Φ : Type u} {n : Nat}

/-- Run the term once as the initializer, take the false edge and return its payload. -/
def wrap (t : Tm Empty Φ n) : RegionLoop Φ n :=
  ⟨t, .inl (.bv 0), .bv 0, .bv 0⟩

theorem wrap_typed {τ : Type*} [TypeFormers τ] [HasTy Φ τ] {Γ : Ctx Empty τ}
    {β : BoundCtx τ n} {A : τ} {a : Tm Empty Φ n} (h : LetIter.LocallyNameless.HasType Φ Γ β a A) :
    (wrap a).WellTyped Γ β A A A :=
  ⟨h, .inl .bv, .bv, .bv⟩

/-- Compare loops by their own control rules in every ambient model. -/
def loopSetoid (Φ : Type u) (n : Nat) : Setoid (RegionLoop Φ n) where
  r a b := ∀ M : Model.{u,v,w} Φ n, a.observe M = b.observe M
  iseqv := ⟨fun _ _ => rfl, fun h M => (h M).symm, fun h h' M => (h M).trans (h' M)⟩

/-- Quotient the SCF control semantics without changing its models. -/
def loops (Φ : Type u) : Behaviour.{u,v,w} Φ where
  Prog n := Quotient (loopSetoid.{u,v,w} Φ n)
  Out := Value
  beh M := Quotient.lift (fun r => r.observe M) (fun _ _ h => h M)

end Silmaril.SSA.IndexedLambdaSSA.SCF
