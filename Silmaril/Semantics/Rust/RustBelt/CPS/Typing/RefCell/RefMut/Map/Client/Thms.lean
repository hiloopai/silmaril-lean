module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Map.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Map.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMutMapClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- The callback splits the registered product borrow and returns its
offset-one component in the original reference box. -/
theorem refmut_map_project_second_type :
    TypedVal (GF := GF) refMapProjectSecond
      (functionOwnership (refmutMapCallbackParams refMapBoolPair boolPacked packedUnit ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_map_project_second_type

variable [ElemG GF (constOF RefCellGhost)]

/-- Use the mapped guard's unique dereference to write and read back true.
End the temporary loan and release the writer through its actual drop. -/
theorem wp_refmut_map_write_drop (β : Lft) (tid : NaInvPoolName) (guard : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refmutType β boolPacked) tid [guard] -∗
      WP (Expr.app refmutMapMappedCont.toExpr [guard.toExpr])
        {{ v, ⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])] }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_map_write_drop β tid guard

/-- Actual boxed acquire, map, second-field update, readback, and drop. -/
theorem wp_refcell_acquire_map_write_drop (β : Lft) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType refMapBoolPair)) tid [x] -∗
      WP (refcellAcquireMapWriteDrop x) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_map_write_drop β tid x

/-- Release the mapped writer's original obligation in the opened
invariant and reacquire exclusive access to the whole original payload. -/
theorem wp_refmut_map_release_reacquire (tid : NaInvPoolName) (count : Location) (γ : GName)
    (β ν : Lft) (original : PackedType GF) :
    ⊢ lftCtx -∗ ▷ refcellInvariant tid count γ β original -∗
      lft_tok G.atomicName 1 ν -∗ writerFragment γ ν -∗
      WP (releaseCountThen count (acquireCountStore count)) {{ v, ⌜v = .lit .poison⌝ ∗
        ∃ writer, refcellInvariant tid count γ β original ∗ exclusiveLoan tid count γ β writer original }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_map_release_reacquire tid count γ β ν original

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
