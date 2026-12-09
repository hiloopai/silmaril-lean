module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Linking.Defs
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Lifetime
open Iris Iris.BI Iris.Std Iris.ProgramLogic

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem supply_values (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (imports : List (Value × Ownership GF))
    (typed : ∀ entry ∈ imports, TypedVal entry.1 entry.2) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      |={⊤}=> NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗ typeCtx tid (valueImportCtx imports) := by
  induction imports with
  | nil =>
    iintro _ _ Hpool HL
    imodintro
    isimp only [valueImportCtx, List.map_nil, typeCtx]
    iframe
  | cons entry rest ih =>
    obtain ⟨value, own⟩ := entry
    iintro #HLft #HE Hpool HL
    ihave Hvalue := typed (value, own) List.mem_cons_self E L
    iunfold typedInstruction at Hvalue
    imod (wp_value_fupd (show Language.IntoVal value.toExpr value from ⟨rfl⟩)).mp $$
      (Hvalue $$ %tid HLft HE Hpool HL []) with ⟨Hpool, HL, Hentry⟩
    · iunfold typeCtx
      itrivial
    imod (ih (fun entry mem => typed entry (List.mem_cons_of_mem _ mem))) $$
      HLft HE Hpool HL with ⟨Hpool, HL, Hrest⟩
    imodintro
    iframe Hpool HL
    have entries : valueImportCtx ((value, own) :: rest) =
        [.hasty value.toExpr own] ++ valueImportCtx rest := rfl
    isimp only [entries]
    iapply (type_ctx_append tid [.hasty value.toExpr own] (valueImportCtx rest)).mpr
    iframe

theorem typed_body_link_values (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (e : Expr) (imports : List (Value × Ownership GF))
    (typed : ∀ entry ∈ imports, TypedVal entry.1 entry.2) :
    typedBody E L C (valueImportCtx imports ++ T) e ⊢ typedBody E L C T e := by
  iunfold typedBody
  iintro Hrun %tid #HLft #HE Hpool HL HC HT
  iapply fupd_wp
  imod supply_values E L tid imports typed $$ HLft HE Hpool HL with ⟨Hpool, HL, Himports⟩
  imodintro
  iapply Hrun $$ %tid HLft HE Hpool HL HC [Himports HT]
  iapply (type_ctx_append tid (valueImportCtx imports) T).mpr
  iframe

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
