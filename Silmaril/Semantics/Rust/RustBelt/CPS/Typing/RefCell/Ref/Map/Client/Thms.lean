module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Map.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMapClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The actual callback computes offset one in a Boolean pair and
returns a boxed shared reference at the same lifetime. -/
theorem ref_map_project_second_type :
    TypedVal (GF := GF) refMapProjectSecond
      (functionOwnership (refMapCallbackParams refMapBoolPair boolPacked packedUnit ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_map_project_second_type

variable [ElemG GF (constOF RefCellGhost)]

/-- Dereference a mapped guard, read the Boolean through the returned
reference, end the temporary borrow, and drop the recovered mapped guard. -/
theorem wp_ref_map_deref_drop (β : Lft) (tid : NaInvPoolName) (guard : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (refType β boolPacked) tid [guard] -∗
      WP (Expr.app refMapMappedCont.toExpr [guard.toExpr])
        {{ v, ⌜v = .lit (.int 1)⌝ ∗ NonAtomicInvariant.own tid ⊤ ∗ localCtx [(β, [])] }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_map_deref_drop β tid guard

/-- The actual boxed acquisition feeds the Boolean pair projection into
the shared map, dereference, read, and drop client in the Some branch. -/
theorem wp_refcell_acquire_map_deref_drop (β : Lft) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(β, [])] -∗
      packedBox (sharedRef β (refcellType refMapBoolPair)) tid [x] -∗
      WP (refcellAcquireMapDerefDrop x) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_map_deref_drop β tid x

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
