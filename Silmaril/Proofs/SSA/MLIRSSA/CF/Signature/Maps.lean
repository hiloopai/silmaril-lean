module

public import Silmaril.SSA.MLIRSSA.CF.Signature.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Width)
open MLIR.Pure (OpSignature Eval)
open CategoryTheory SSA.CalculusInstitution

variable {O P : OpSignature}

private def leaves : SSA.Ty Width → List Width
  | .base w => [w]
  | .prod a b => leaves a ++ leaves b
  | _ => []

private theorem leaves_layout : (A : List Width) → leaves (layout A) = A
  | [] => rfl
  | [_] => rfl
  | w :: x :: xs => congrArg (w :: ·) (leaves_layout (x :: xs))

theorem layout_injective : Function.Injective layout :=
  Function.LeftInverse.injective leaves_layout

private theorem fixes_test (f : WordMap O P) : f.val.pop .test = Prim.test := by
  have ht := f.val.ptrg .test
  rw [f.property, substTy_id] at ht
  cases h : f.val.pop .test with
  | test => rfl
  | op q => rw [h] at ht; cases ht

private theorem preserves (f : WordMap O P) {A : List Width} {w : Width} (p : O A w) :
    ∃ q : P A w, f.val.pop (.op p) = .op q := by
  have hs := f.val.psrc (.op p)
  have ht := f.val.ptrg (.op p)
  rw [f.property, substTy_id] at hs ht
  cases h : f.val.pop (.op p) with
  | test => rw [h] at ht; cases ht
  | op q =>
    rw [h] at hs ht
    cases layout_injective hs
    cases SSA.Ty.base.inj ht
    exact ⟨q, rfl⟩

theorem toWordMap_bijective : Function.Bijective (toWordMap (O := O) (P := P)) := by
  constructor
  · intro f g h
    funext A w
    apply ConcreteCategory.hom_ext
    intro p
    have hh := congrArg (fun m : WordMap O P => m.val.pop (.op p)) h
    exact eq_of_heq (Prim.op.inj hh).2.2
  · intro f
    let g : O ⟶ P := fun A w => ↾fun (p : O A w) => (preserves f p).choose
    refine ⟨g, Subtype.ext (SigMap.ext f.property.symm ?_ ?_)⟩
    · funext p
      cases p with
      | op p => exact (preserves f p).choose_spec.symm
      | test => exact (fixes_test f).symm
    · funext e; exact Empty.elim e

theorem restrict_interp (f : O ⟶ P) (ev : Eval P) :
    Freyd.restrict (sigMap f) (interp ev) =
      interp (fun {args w} p => ev (f args w p)) := by
  refine Freyd.interp_ext rfl ?_ ?_
  · intro p
    refine (Freyd.restrict_pop _ _ p).trans ?_
    cases p <;> rfl
  · intro e; exact Empty.elim e

end Silmaril.Proofs.MLIRSSA.CF
