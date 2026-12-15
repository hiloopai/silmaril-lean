module

public import Silmaril.Calculi.MLIRSSA.Thms
public import Silmaril.SSA.MLIRSSA.Models.Thms
public import Silmaril.SSA.IndexedProducts.Institution
public import Silmaril.SSA.MLIR.Institution.Regionless.Thms
public import Silmaril.SSA.MLIR.Institution.Translation.Thms

/-! Canonical typed equations with native finite-exit satisfaction. -/

@[expose] public section

namespace Silmaril.MLIRSSA

open MLIR.Institution CategoryTheory Logic.Institution
open Calculi.SSABridge (Op toRegion)

inductive Backend
  | intrinsic
  | lambdaSSA

namespace Backend

variable (b : Backend) {S : MLIR.Institution.Signature false} {n m : Nat}
  {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

/-- Raw target syntax at a named interface. The λSSA code itself is unannotated. -/
def Code (b : Backend) (S : MLIR.Institution.Signature false)
    (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) : Type :=
  match b with
  | .intrinsic => SSA.Tm (sig S) .pure [packet Γ] (packet Δ)
  | .lambdaSSA => Isotope.LambdaSSA.Region (Op (sig S))

def emit (b : Backend) (p : Block S Γ Δ) : b.Code S Γ Δ :=
  match b with
  | .intrinsic => block p
  | .lambdaSSA => region p

/-- Use the existing SSA compiler to observe intrinsic programs. -/
def native (b : Backend) : b.Code S Γ Δ → Isotope.LambdaSSA.Region (Op (sig S)) :=
  match b with
  | .intrinsic => toRegion
  | .lambdaSSA => id

theorem native_emit (p : Block S Γ Δ) : b.native (b.emit p) = region p := by
  cases b <;> rfl

theorem injective : Function.Injective (b.emit (S := S) (Γ := Γ) (Δ := Δ)) :=
  fun p q h => region_injective ((b.native_emit p).symm.trans
    ((congrArg b.native h).trans (b.native_emit q)))

/-- Raw code with a propositional image condition. No source term is carried as data. -/
abbrev Normal (b : Backend) (S : MLIR.Institution.Signature false)
    (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) := Set.range (b.emit (S := S) (Γ := Γ) (Δ := Δ))

noncomputable def blocks : Block S Γ Δ ≃ b.Normal S Γ Δ :=
  Equiv.ofInjective b.emit b.injective

/-- Keep both ordered profiles. Packed types alone could lose arity information. -/
structure Sentence (S : MLIR.Institution.Signature false) where
  inputs : Nat
  outputs : Nat
  context : Fin inputs → S.Ty
  results : Fin outputs → S.Ty
  lhs : b.Normal S context results
  rhs : b.Normal S context results

noncomputable def sentences (S : MLIR.Institution.Signature false) : Equation S ≃ b.Sentence S where
  toFun e := ⟨e.inputs, e.outputs, e.context, e.results, b.blocks e.lhs, b.blocks e.rhs⟩
  invFun e := ⟨e.inputs, e.outputs, e.context, e.results, b.blocks.symm e.lhs, b.blocks.symm e.rhs⟩
  left_inv e := congrArg₂ (Equation.mk _ _ e.context e.results)
    (b.blocks.symm_apply_apply _) (b.blocks.symm_apply_apply _)
  right_inv e := congrArg₂ (Sentence.mk _ _ e.context e.results)
    (b.blocks.apply_symm_apply _) (b.blocks.apply_symm_apply _)

/-- Evaluate the two target codes. Readback is unnecessary for satisfaction. -/
def room (S : MLIR.Institution.Signature false) : Room.{0,1,1} where
  Sen := b.Sentence S
  Mod := Cat.of (Discrete (BinaryModel S))
  Sat M e := exits M.as.indexed e.context (b.native e.lhs.val) =
    exits M.as.indexed e.context (b.native e.rhs.val)

end Backend

end Silmaril.MLIRSSA
