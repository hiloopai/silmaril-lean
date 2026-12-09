module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem block_hasty (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (own : Ownership GF) :
    TypeCtxIncl E L [.hasty p own] [.blocked p κ own] := by
  intro tid q
  iintro _ _ HL HT
  isimp only [typeCtx, typeCtxEntry] at HT
  icases HT with ⟨⟨%v, %evaluated, Hown⟩, _⟩
  imodintro
  iframe HL
  isimp only [typeCtx, typeCtxEntry]
  isplitl [Hown]
  · iexists v
    isplitl []
    · ipureintro
      exact evaluated
    · iintro _
      imodintro
      iexact Hown
  · itrivial

theorem tctx_reborrow_shr (E : ExternalCtx) (L : LocalCtx) (p : Expr) (ty : PackedType GF)
    {long short : Lft} (incl : Borrow.LocalLifetimeIncl (GF := GF) E L short long) :
    TypeCtxIncl E L [.hasty p (sharedRef long ty).own]
      [.hasty p (sharedRef short ty).own, .blocked p long (sharedRef long ty).own] := by
  have copy : OwnershipCopy (sharedRef long ty).own := by
    intro tid vs
    change Persistent (CPS.Typing.Shared.shrOwnership (ty.shared long) tid vs)
    unfold CPS.Typing.Shared.shrOwnership
    split <;> infer_instance
  exact tctx_incl_trans E L (copy_tctx_incl E L p _ copy)
    (tctx_incl_app E L (tctx_incl_shared_lifetime E L p ty ty incl (subtype_refl E L ty))
      (block_hasty E L p long (sharedRef long ty).own))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared
