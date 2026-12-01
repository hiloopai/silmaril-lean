module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem bind_item {E : CoPset} (frame : ContextItem) {e whole : Expr}
    (fills : frame.fill e = whole) (post : Value → IProp GF) :
    WP e @ E {{ v, WP (frame.fill v.toExpr) @ E {{ post }} }} ⊢ WP whole @ E {{ post }} :=
  fills ▸ wp_bind (EvContext.fill ([frame] : CPS.Context))

theorem type_assign_one_instr (E : ExternalCtx) (L : LocalCtx)
    (input own output : Ownership GF) (access : ⊢ typedWrite E L input 1 own output)
    (p rhs : Expr) :
    ⊢ typedInstruction E L [.hasty p input, .hasty rhs own]
      (.write .na1 p rhs) (fun _ => [.hasty p output]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, Hr, _⟩
  iapply bind_item (.writeL .na1 rhs) (e := p) (whole := .write .na1 p rhs) rfl
  iapply wp_hasty ⊤ tid p input _ $$ Hp
  iintro %pv %eval Hp
  isimp only [ContextItem.fill]
  iapply bind_item (.writeR .na1 pv) (e := rhs) (whole := .write .na1 pv.toExpr rhs) rfl
  iapply wp_hasty ⊤ tid rhs own _ $$ Hr
  iintro %value _ Hnew
  isimp only [ContextItem.fill]
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hwrite := access
  iunfold typedWrite at Hwrite
  imod Hwrite $$ %pv %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE HL Hp with
    ⟨%l, %vs, %facts, Hcells, Hclose⟩
  obtain ⟨len, rfl⟩ := facts
  obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  have address : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [address]
  iapply wp_fupd
  ihave Hwp := wp_write_na (GF := GF) ⊤ l old (toValue_toExpr value) $$ [Hcell]
  · inext
    iexact Hcell
  iapply wp_wand $$ Hwp
  iintro %_ ⟨_, Hcell⟩
  imod Hclose $$ [Hcell Hnew] with ⟨HL, Hp⟩
  · inext
    iunfold ownedCells
    iexists [value]
    isimp only [mapstoVec]
    iframe
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL
  isplitl [Hp]
  · iapply (tctx_hasty_val' tid p (.lit (.loc l)) output eval).mpr $$ Hp
  · itrivial

theorem type_deref_one_instr (E : ExternalCtx) (L : LocalCtx)
    (input own output : Ownership GF) (sized : OwnershipHasSize own 1)
    (access : ⊢ typedRead E L input own output) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p input] (.read .na1 p)
      (fun v => [.hasty p output, .hasty v.toExpr own]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  iapply bind_item (.read .na1) (e := p) (whole := .read .na1 p) rfl
  iapply wp_hasty ⊤ tid p input _ $$ Hp
  iintro %pv %eval Hp
  isimp only [ContextItem.fill]
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hread := access
  iunfold typedRead at Hread
  imod Hread $$ %pv %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE Hpool HL Hp with
    ⟨%l, %vs, %q, %address, Hcells, Hown, Hclose⟩
  subst pv
  icases persistent_entails_right (later_mono (sized tid vs)) $$ Hown with ⟨Hsize, Hown⟩
  imod Hsize with %len
  obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [locExpr]
  iapply wp_fupd
  ihave Hwp := wp_read_na (GF := GF) ⊤ l q old $$ [Hcell]
  · iapply later_intro $$ Hcell
  have notVal : toVal (Expr.read .na1 (.lit (.loc l))) = none := rfl
  have age := wp_frame_step_l' (s := .NotStuck) (E₁ := ⊤) (E₂ := ⊤)
    (R := own tid [old]) (Φ := fun w => iprop(⌜w = old⌝ ∗ mapsto l q old))
    notVal LawfulSet.subset_refl
  ihave Haged := age $$ [$Hown $Hwp]
  iapply wp_wand $$ Haged
  iintro %v ⟨Hresult, %eq, Hcell⟩
  subst v
  imod Hclose $$ [Hcell] with ⟨Hpool, HL, Hp⟩
  · isimp only [mapstoVec]
    iframe
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL
  isplitl [Hp]
  · iapply (tctx_hasty_val' tid p (.lit (.loc l)) output eval).mpr $$ Hp
  · have result := (type_ctx_value tid old own).mpr
    simp only [typeCtx] at result
    iapply result $$ Hresult

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
