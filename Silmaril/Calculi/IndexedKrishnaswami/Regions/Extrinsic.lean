module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Full
public import Silmaril.Calculi.IndexedKrishnaswami.Thms
public import Silmaril.SSA.IndexedLambdaSSA.Typing.Thms

/-!
# Typed indexed spellings of the extrinsic packet compilers

This new bridge uses the existing Isotope expansions of λSSA and
LetIter, and Neel Krishnaswami's intrinsic packet compiler.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIRSSA (sig packet block region)
open Silmaril.Calculi.SSABridge (Op toIter typeCode context)
open Silmaril.Isotope.Morphism.SSAIter (compileSingle)

inductive Extrinsic
  | letIter
  | lambdaSSA

namespace Extrinsic

variable (t : Extrinsic) (d : Dialect) {S : Silmaril.MLIR.Institution.Signature false}
    {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

def Raw (t : Extrinsic) (d : Dialect) (S : Silmaril.MLIR.Institution.Signature false) :=
  match t with
  | .letIter => Silmaril.SSA.IndexedLambdaSSA.Iter d Empty (Op (sig S)) 1
  | .lambdaSSA => Silmaril.SSA.IndexedLambdaSSA.Region d (Op (sig S))

def Binary (t : Extrinsic) (S : Silmaril.MLIR.Institution.Signature false) :=
  match t with
  | .letIter => Silmaril.Isotope.LetIter.LocallyNameless.Tm Empty (Op (sig S)) 1
  | .lambdaSSA => Silmaril.Isotope.LambdaSSA.Region (Op (sig S))

def split (t : Extrinsic) (d : Dialect) (S : Silmaril.MLIR.Institution.Signature false) :
    Silmaril.SSA.IndexedProducts.Split (t.Raw d S) (t.Binary S) :=
  match t with
  | .letIter => Silmaril.SSA.IndexedLambdaSSA.Iter.presentation d
  | .lambdaSSA => Silmaril.SSA.IndexedLambdaSSA.Region.presentation d

def compile (t : Extrinsic) (u : Silmaril.MLIR.Institution.Block S Γ Δ) : t.Binary S :=
  match t with
  | .letIter => toIter (block u)
  | .lambdaSSA => region u

def run (t : Extrinsic) : t.Binary S → Silmaril.Isotope.LambdaSSA.Region (Op (sig S)) :=
  match t with
  | .letIter => compileSingle
  | .lambdaSSA => id

theorem run_compile (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    t.run (t.compile u) = region u := by cases t <;> rfl

/-- Use the existing quotation. Wide packets can be spelled as nested pairs. -/
def emit (u : Silmaril.MLIR.Institution.Block S Γ Δ) : t.Raw d S :=
  (t.split d S).quote (t.compile u)

theorem expand_emit (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (t.split d S).expand (t.emit d u) = t.compile u := (t.split d S).expand_quote _

theorem iter_typed (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Silmaril.SSA.IndexedLambdaSSA.Iter.Typed .nil (context (S := sig S) [packet Γ])
      (letIter.emit d u) (typeCode (packet Δ)) :=
  Silmaril.SSA.IndexedLambdaSSA.Iter.typed_quote d (Silmaril.Calculi.SSABridge.toIter_typed (block u))

theorem region_typed (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Silmaril.SSA.IndexedLambdaSSA.Region.Typed (context (S := sig S) [packet Γ]).toList
      (lambdaSSA.emit d u) [typeCode (packet Δ)] :=
  Silmaril.SSA.IndexedLambdaSSA.Region.typed_quote d (Silmaril.MLIRSSA.region_typed u)

/-- Any spelling with the same expansion represents the same program. -/
def written (u : Silmaril.MLIR.Institution.Block S Γ Δ) : (t.split d S).Classes :=
  (t.split d S).classOf (t.emit d u)

/-- No source witness or particular spelling is required for a candidate. -/
theorem class_eq_written_iff (v : t.Raw d S) (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (t.split d S).classOf v = t.written d u ↔ (t.split d S).expand v = t.compile u := by
  rw [written, (t.split d S).classOf_eq_iff, expand_emit]

def native (s : (t.split d S).Classes) := t.run ((t.split d S).equiv s)

theorem native_written (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    t.native d (t.written d u) = region u :=
  (congrArg t.run (t.expand_emit d u)).trans (t.run_compile u)

theorem injective : Function.Injective (t.written d (S := S) (Γ := Γ) (Δ := Δ)) :=
  fun u v h => Silmaril.MLIRSSA.region_injective ((t.native_written d u).symm.trans
    ((congrArg (t.native d) h).trans (t.native_written d v)))

abbrev Normal (S : Silmaril.MLIR.Institution.Signature false) (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) :=
  Set.range (t.written d (S := S) (Γ := Γ) (Δ := Δ))

noncomputable def blocks : Silmaril.MLIR.Institution.Block S Γ Δ ≃ t.Normal d S Γ Δ :=
  Equiv.ofInjective (t.written d) (t.injective d)

end Extrinsic
end SSA.Indexed.MLIR.Regions
