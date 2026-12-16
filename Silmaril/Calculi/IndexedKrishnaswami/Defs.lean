module

public import Silmaril.SSA.IndexedKrishnaswami.MLIR
public import Silmaril.Calculi.MLIRSSA.Institution.Thms

/-!
# The regionless MLIR image in Neel Krishnaswami's indexed λ_iter

Keep ordered profiles and quotient by equality of expanded terms. Membership
in the binary compiler image is a proposition, so the target carries no
copy of the source block. The evaluator uses actual native λSSA exits.
-/

@[expose] public section

namespace SSA.Indexed.MLIR

open Silmaril.MLIRSSA (packet sig Backend BinaryModel exits)
open Silmaril.Calculi.SSABridge (toRegion)
open Silmaril.MLIR.Institution (Model Equation)
open CategoryTheory Silmaril.Logic.Institution

abbrev Vocabulary := Silmaril.MLIR.Institution.Signature false

variable (d : Dialect) {S : Vocabulary} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

abbrev code (S : Vocabulary) (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) :=
  Expr.split d (S := sig S) (ε := .pure) (Γ := [packet Γ]) (A := packet Δ)

/-- Any spelling whose expansion belongs to the regionless MLIR image. -/
def Normal (S : Vocabulary) (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) :=
  {x : (code d S Γ Δ).Classes // (code d S Γ Δ).equiv x ∈ Backend.intrinsic.Normal S Γ Δ}

def lower : Normal d S Γ Δ ≃ Backend.intrinsic.Normal S Γ Δ :=
  (code d S Γ Δ).equiv.subtypeEquiv (fun _ => Iff.rfl)

/-- Every spelling profile can quote binary packets. A layout additionally
lets the compiler emit a single indexed tuple of the original arity. -/
noncomputable def blocks : Silmaril.MLIR.Institution.Block S Γ Δ ≃ Normal d S Γ Δ :=
  Backend.intrinsic.blocks.trans (lower d).symm

def emitted (layout : Layout d) (p : Silmaril.MLIR.Institution.Block S Γ Δ) : Normal d S Γ Δ :=
  ⟨(code d S Γ Δ).classOf (emit layout p), p, (emit_expand layout p).symm⟩

/-- Retain the ordered interfaces even for empty and singleton packets. -/
structure Sentence (S : Vocabulary) where
  inputs : Nat
  outputs : Nat
  context : Fin inputs → S.Ty
  results : Fin outputs → S.Ty
  lhs : Normal d S context results
  rhs : Normal d S context results

def sentences (S : Vocabulary) : Sentence d S ≃ Backend.intrinsic.Sentence S where
  toFun e := ⟨e.inputs, e.outputs, e.context, e.results, lower d e.lhs, lower d e.rhs⟩
  invFun e := ⟨e.inputs, e.outputs, e.context, e.results, (lower d).symm e.lhs, (lower d).symm e.rhs⟩
  left_inv e := congrArg₂ (Sentence.mk _ _ e.context e.results)
    ((lower d).symm_apply_apply _) ((lower d).symm_apply_apply _)
  right_inv e := congrArg₂ (Backend.Sentence.mk _ _ e.context e.results)
    ((lower d).apply_symm_apply _) ((lower d).apply_symm_apply _)

def room (S : Vocabulary) : Room.{0,1,1} where
  Sen := Sentence d S
  Mod := Cat.of (Discrete (BinaryModel S))
  Sat M e := exits M.as.indexed e.context (toRegion ((lower d e.lhs).val)) =
    exits M.as.indexed e.context (toRegion ((lower d e.rhs).val))

noncomputable def roomIso (S : Vocabulary) : room d S ≅ Backend.intrinsic.institution.obj S :=
  Silmaril.SSA.IndexedProducts.roomIso (sentences d S) (Iso.refl _) (fun _ _ => Iff.rfl)

/-- Read back and rename the complete operation profiles, then recompile.
The model part is the native binary reduct. -/
noncomputable def institution : Vocabulary ⥤ Room.{0,1,1} where
  obj := room d
  map {S T} f := (roomIso d S).hom ≫ Backend.intrinsic.institution.map f ≫ (roomIso d T).inv
  map_id S := by simp
  map_comp f g := by simp [Category.assoc]

end SSA.Indexed.MLIR
