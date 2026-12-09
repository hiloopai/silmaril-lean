module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem invalid_owner (n size : Nat) (own : Ownership GF) (tid : NaInvPoolName)
    (vs : List Value) (bad : ¬ ∃ l : Location, vs = [.lit (.loc l)]) :
    ownPtrOwnership n size own tid vs = iprop(False) := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    cases v with
    | recursive => rfl
    | lit lit =>
      cases lit <;> try rfl
      cases rest with
      | cons => rfl
      | nil => exact (bad ⟨_, rfl⟩).elim

theorem type_deref_uniq_own_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (p : Expr) (n size : Nat) (own : Ownership GF) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ (ownPtrOwnership n size own))]
      (.read .na1 p) (fun v => [.hasty v.toExpr (uniqOwnership κ own)]) := by
  let ptr := ownPtrOwnership n size own
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  have bindRead (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.read .na1 v.toExpr) {{ post }} }} ⊢ WP (Expr.read .na1 p) {{ post }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  iapply bindRead
  iapply wp_hasty ⊤ tid p (uniqOwnership κ ptr) _ $$ Hp
  iintro %pv _ Hp
  cases pv
  case' lit lit => cases lit
  case lit.loc l =>
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    have top : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
    imod alive ⊤ 1 top $$ HE HL with ⟨%q, Htok, Hreturn⟩
    iunfold lftCtx at HLft
    let P := ownedCells l ptr tid
    have shape : uniqOwnership κ ptr tid [.lit (.loc l)] =
        bor G.atomicName G.intersectionName κ P := rfl
    isimp only [shape] at Hp
    imod bor_acc_cons G.atomicName G.intersectionName κ P q ⊤ top $$ HLft Hp Htok with
      ⟨Hcells, Hclose⟩
    isimp only [P, ownedCells] at Hcells
    icases later_exists.mpr $$ Hcells with ⟨%vs, Hcells⟩
    by_cases good : ∃ inner : Location, vs = [.lit (.loc inner)]
    · obtain ⟨inner, rfl⟩ := good
      let value : Value := .lit (.loc inner)
      let cells := ownedCells inner own tid
      let free := freeableSize (GF := GF) n size inner
      let cell := mapsto (GF := GF) l 1 value
      have fields : ptr tid [value] = iprop(▷ cells ∗ ▷ free) := rfl
      isimp only [fields, value, mapstoVec, later_sep] at Hcells
      icases Hcells with ⟨⟨Hcell, _⟩, Hresources⟩
      imodintro
      isimp only [Value.toExpr]
      iapply wp_fupd
      ihave Hwp := wp_read_na ⊤ l 1 value $$ Hcell
      have notVal : toVal (Expr.read .na1 (.lit (.loc l))) = none := rfl
      have step := wp_frame_step_l (s := .NotStuck) (E₁ := ⊤) (E₂ := ⊤)
        (R := iprop(▷ cells ∗ ▷ free)) (Φ := fun w => iprop(⌜w = value⌝ ∗ cell))
        notVal LawfulSet.subset_refl
      ihave Hread := step $$ [$Hresources $Hwp]
      iapply wp_wand $$ Hread
      iintro %w ⟨⟨Hcells, Hfree⟩, %eq, Hcell⟩
      subst w
      let Q := iprop(cell ∗ (free ∗ cells))
      ihave Hrestore : iprop(▷ (▷ Q ={∅}=∗ ▷ P)) $$ []
      · inext
        iintro Hnew
        imodintro
        inext
        isimp only [Q] at Hnew
        icases Hnew with ⟨Hcell, Hfree, Hcells⟩
        isimp only [P, ownedCells]
        iexists [value]
        isimp only [fields, mapstoVec]
        isplitl [Hcell]
        · iframe Hcell
        · isplitl [Hcells]
          · iapply later_intro $$ Hcells
          · iapply later_intro $$ Hfree
      ihave Hnew : iprop(▷ Q) $$ [Hcell Hfree Hcells]
      · isimp only [Q, later_sep]
        isplitl [Hcell]
        · iapply later_intro $$ Hcell
        · iframe Hfree Hcells
      imod Hclose $$ %Q Hrestore Hnew with ⟨Hloan, Htok⟩
      imod bor_sep G.atomicName G.intersectionName κ cell iprop(free ∗ cells) ⊤ top $$
        HLft Hloan with ⟨_, Hloan⟩
      imod bor_sep G.atomicName G.intersectionName κ free cells ⊤ top $$
        HLft Hloan with ⟨_, Hloan⟩
      imod Hreturn $$ Htok with HL
      imodintro
      isimp only [local_ctx_at_one L] at HL
      iframe Hpool HL
      have result := (type_ctx_value (GF := GF) tid value (uniqOwnership κ own)).mpr
      simp only [typeCtx, value, Value.toExpr] at result
      isimp only [value]
      iapply result
      isimp only [value, uniqOwnership]
      iexact Hloan
    · isimp only [ptr, invalid_owner n size own tid vs good, later_sep] at Hcells
      icases Hcells with ⟨_, Hbad⟩
      imod Hbad with ⟨⟩
  all_goals
    iunfold uniqOwnership at Hp
    icases Hp with ⟨⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
