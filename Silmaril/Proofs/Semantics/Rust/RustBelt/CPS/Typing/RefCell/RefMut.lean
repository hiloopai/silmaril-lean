module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Lifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Shared Shared.UniqueRef
open Iris Iris.BI Iris.OFE Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

theorem refmut_own_size (α : Lft) (ty : PackedType GF) :
    OwnershipHasSize (refmutOwnership α ty) 2 := by
  intro tid vs
  unfold refmutOwnership
  split
  · exact pure_intro rfl
  · exact false_elim

private theorem invalid_refmut_vector (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (vs : List Value) (bad : ¬ ∃ v c : Location, vs = [.lit (.loc v), .lit (.loc c)]) :
    refmutOwnership α ty tid vs = iprop(False) := by
  unfold refmutOwnership
  split
  · exact (bad ⟨_, _, rfl⟩).elim
  · rfl

private noncomputable def payloadLoan (α ν : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (value : Location) : IProp GF :=
  bor G.atomicName G.intersectionName (lft_intersect α ν) (ownedCells value ty.own tid)

private noncomputable def guardAuthority (α ν : Lft) (tid : NaInvPoolName)
    (count : Location) : IProp GF :=
  iprop(∃ (γ : GName) (β : Lft) (original : PackedType GF),
    lft_incl G.atomicName α β ∗ naBorrow β tid refcellInvN (refcellInvariant tid count γ β original) ∗
    writerFragment γ ν)

private theorem refmut_fields (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (value count : Location) :
    refmutOwnership α ty tid [.lit (.loc value), .lit (.loc count)] ⊣⊢
      iprop(∃ ν : Lft, payloadLoan α ν ty tid value ∗
        lft_tok G.atomicName 1 ν ∗ guardAuthority α ν tid count) := by
  constructor
  · iunfold refmutOwnership, payloadLoan, guardAuthority
    iintro ⟨%ν, %γ, %β, %original, Hloan, Hincl, Hinv, Htok, Hfrag⟩
    iexists ν
    iframe Hloan Htok
    iexists γ, β, original
    iframe Hincl Hinv Hfrag
  · iunfold refmutOwnership, payloadLoan, guardAuthority
    iintro ⟨%ν, Hloan, Htok, %γ, %β, %original, Hincl, Hinv, Hfrag⟩
    iexists ν, γ, β, original
    iframe Hloan Hincl Hinv Htok Hfrag

omit [ElemG GF (constOF RefCellGhost)] in
private theorem token_fracture_inclusion (κ ν : Lft) :
    ⊢ lftCtx -∗ fracturedBorrow κ (fun r => lft_tok G.atomicName r ν) -∗
      lft_incl G.atomicName κ ν := by
  have unscale :
      (fun r : Qp => lft_tok (GF := GF) G.atomicName
        ⟨(1 : Qp).val * r.val, Rat.mul_pos (1 : Qp).2 r.2⟩ ν) =
      (fun r : Qp => lft_tok (GF := GF) G.atomicName r ν) := by
    funext r
    congr 1
    apply Subtype.ext
    exact Rat.one_mul r.val
  simpa only [unscale] using (frac_bor_lft_incl (GF := GF) κ ν 1)

theorem refmut_borrow_parts (α : Lft) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refmutOwnership α ty) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ ∃ (value count : Location) (ν : Lft),
        bor G.atomicName G.intersectionName κ (mapstoVec l 1 [.lit (.loc value), .lit (.loc count)]) ∗
        bor G.atomicName G.intersectionName κ
          (bor G.atomicName G.intersectionName (lft_intersect α ν) (ownedCells value ty.own tid)) ∗
        lft_incl G.atomicName κ ν ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hborrow Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  have cells : ownedCells l (refmutOwnership α ty) tid =
      iprop(∃ vs, mapstoVec l 1 vs ∗ refmutOwnership α ty tid vs) := rfl
  isimp only [cells] at Hborrow
  imod bor_exists G.atomicName G.intersectionName κ
    (fun vs => iprop(mapstoVec l 1 vs ∗ refmutOwnership α ty tid vs)) E hE $$
    Hctx Hborrow with ⟨%vs, Hborrow⟩
  imod bor_sep G.atomicName G.intersectionName κ (mapstoVec l 1 vs)
    (refmutOwnership α ty tid vs) E hE $$ Hctx Hborrow with ⟨Hcells, Hguard⟩
  by_cases good : ∃ value count : Location, vs = [.lit (.loc value), .lit (.loc count)]
  · obtain ⟨value, count, rfl⟩ := good
    let fields ν := iprop(payloadLoan α ν ty tid value ∗ lft_tok G.atomicName 1 ν ∗
      guardAuthority α ν tid count)
    ihave Hguard := bor_iff κ (refmutOwnership α ty tid [.lit (.loc value), .lit (.loc count)])
      iprop(∃ ν : Lft, fields ν) $$ [] Hguard
    · inext
      iintro !>
      isplit
      · iintro H
        iapply (refmut_fields α ty tid value count).mp $$ H
      · iintro H
        iapply (refmut_fields α ty tid value count).mpr $$ H
    letI : Inhabited Lft := ⟨static⟩
    imod bor_exists G.atomicName G.intersectionName κ fields E hE $$
      Hctx Hguard with ⟨%ν, Hguard⟩
    isimp only [fields] at Hguard
    imod bor_sep G.atomicName G.intersectionName κ (payloadLoan α ν ty tid value)
      iprop(lft_tok G.atomicName 1 ν ∗ guardAuthority α ν tid count) E hE $$
      Hctx Hguard with ⟨Hnested, Hrest⟩
    imod bor_sep G.atomicName G.intersectionName κ (lft_tok G.atomicName 1 ν)
      (guardAuthority α ν tid count) E hE $$ Hctx Hrest with ⟨Hν, _⟩
    imod bor_fracture κ (fun r => lft_tok G.atomicName r ν) E hE $$ HLft Hν with Hν
    ihave #Hincl := token_fracture_inclusion κ ν $$ HLft Hν
    imodintro
    iexists value, count, ν
    iunfold payloadLoan at Hnested
    iframe Hcells Hnested Hincl Htok
  · isimp only [invalid_refmut_vector α ty tid vs good] at Hguard
    imod bor_persistent_tok G.atomicName G.intersectionName κ iprop(False) q E hE $$
      Hctx Hguard Htok with ⟨Hbad, _⟩
    imod Hbad with ⟨⟩

theorem refmut_share (α : Lft) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refmutOwnership α ty) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ refmutShared α ty κ tid l ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hborrow Htok
  imod refmut_borrow_parts α ty κ tid l q E hE $$ HLft Hborrow Htok with
    ⟨%value, %count, %ν, Hcells, Hnested, #Hincl, Htok⟩
  imod bor_fracture κ (fun r => mapstoVec l r [.lit (.loc value), .lit (.loc count)]) E hE $$
    HLft Hcells with Hcells
  have delay := delay_sharing_nested ty.toPointee (lft_intersect α ν) κ (lft_intersect α κ)
    tid value E hE
  simp only [show ty.toPointee.own = ty.own from rfl] at delay
  imod delay $$ HLft [] Hnested with Hdelayed
  · inext
    ihave #Hα := lft_intersect_incl_l (GF := GF) G.atomicName α κ
    ihave #Hκ := lft_intersect_incl_r (GF := GF) G.atomicName α κ
    ihave #Hν := lft_incl_trans G.atomicName (lft_intersect α κ) κ ν $$ Hκ Hincl
    ihave #Hloan := lft_incl_glb G.atomicName (lft_intersect α κ) α ν $$ Hα Hν
    iapply lft_incl_glb G.atomicName (lft_intersect α κ) (lft_intersect α ν) κ $$ Hloan Hκ
  imodintro
  iframe Htok
  iunfold refmutShared
  iexists value, count
  iframe Hcells Hdelayed

omit [ElemG GF (constOF RefCellGhost)] in
theorem refmut_shared_shorten (α : Lft) (ty : PackedType GF) (κ κ' : Lft)
    (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ refmutShared α ty κ tid l -∗ refmutShared α ty κ' tid l := by
  iunfold refmutShared
  iintro #Hincl ⟨%value, %count, Hcells, Hdelayed⟩
  iexists value, count
  isplitl [Hcells]
  · iapply frac_bor_shorten κ' κ (fun r => mapstoVec l r [.lit (.loc value), .lit (.loc count)]) $$
      Hincl Hcells
  ihave #Hjoint := lft_intersect_mono G.atomicName α α κ' κ $$ [] Hincl
  · iapply lft_incl_refl
  iapply delayed_sharing_mono ty ty (lft_intersect α κ) (lft_intersect α κ') tid value $$
    Hjoint [] Hdelayed
  iintro !> %_ %_ %_ H
  iexact H

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refmut_read_shared (α κ : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (qα qκ : Qp) (F : CoPset) :
    ⊢ lftCtx -∗ refmutShared α ty κ tid l -∗ lft_tok G.atomicName qα α -∗
      lft_tok G.atomicName qκ κ -∗ NonAtomicInvariant.own tid F -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        ∃ value : Location, ⌜v = .lit (.loc value)⌝ ∗ ty.shared (lft_intersect α κ) tid value ∗
          lft_tok G.atomicName qα α ∗ lft_tok G.atomicName qκ κ ∗ NonAtomicInvariant.own tid F }} := by
  iunfold refmutShared
  iintro #HLft ⟨%value, %count, Hcells, Hdelayed⟩ Hα Hκ Hpool
  let pointers : List Value := [.lit (.loc value), .lit (.loc count)]
  let P := fun r => mapstoVec (GF := GF) l r pointers
  let reduced : CoPset := ⊤ \ ↑shrN
  letI : Fractional P := mapstoVec_fractional l pointers
  have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional qκ.half qκ.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Hκ with ⟨HcellsTok, Hκ⟩
  iapply fupd_wp
  imod frac_bor_acc κ P qκ.half ⊤ CoPset.subseteq_top $$
    HLft Hcells HcellsTok with ⟨%r, Hcells, Hclose⟩
  icases lft_intersect_acc G.atomicName α κ qα qκ.half $$ Hα Hκ with ⟨%p, Hjoint, Hsplit⟩
  iunfold delayedSharing at Hdelayed
  have full : (↑shrN ∪ ↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  ihave Hstep := Hdelayed $$ %(⊤ : CoPset) %p %full Hjoint
  have vector : P r = iprop(mapsto l r (.lit (.loc value)) ∗
      mapstoVec (l.shift 1) r [.lit (.loc count)]) := rfl
  ihave ⟨Hvalue, Hcount⟩ : iprop(▷ mapsto l r (.lit (.loc value)) ∗
      ▷ mapstoVec (l.shift 1) r [.lit (.loc count)]) $$ [Hcells]
  · isimp only [vector] at Hcells
    iapply later_sep.mp
    iexact Hcells
  imodintro
  iapply wp_fupd
  ihave Hread := wp_read_na (GF := GF) reduced l r (.lit (.loc value)) $$ Hvalue
  have frame := wp_frame_step_l (s := .NotStuck) (E₁ := ⊤) (E₂ := reduced)
    (e := Expr.read .na1 (.lit (.loc l)))
    (R := iprop(ty.shared (lft_intersect α κ) tid value ∗ lft_tok G.atomicName p (lft_intersect α κ)))
    (Φ := fun w => iprop(⌜w = .lit (.loc value)⌝ ∗ mapsto l r (.lit (.loc value))))
    rfl CoPset.subseteq_top
  have shared : ty.toPointee.shared = ty.shared := rfl
  isimp only [shared] at Hstep
  ihave Hread := frame $$ [$Hstep $Hread]
  iapply wp_wand $$ Hread
  iintro %v ⟨⟨Hshared, Hjoint⟩, %eq, Hvalue⟩
  icases Hsplit $$ Hjoint with ⟨Hα, Hκ⟩
  imod Hclose $$ [Hvalue Hcount] with HcellsTok
  · inext
    isimp only [vector]
    iframe Hvalue Hcount
  ihave Hκ := halves.mpr $$ [$HcellsTok $Hκ]
  imodintro
  iexists value
  iframe %eq Hshared Hα Hκ Hpool

theorem wp_refmut_share_read (α κ : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (qα qκ : Qp) (F : CoPset) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refmutOwnership α ty) tid) -∗
      lft_tok G.atomicName qα α -∗ lft_tok G.atomicName qκ κ -∗ NonAtomicInvariant.own tid F -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        ∃ value : Location, ⌜v = .lit (.loc value)⌝ ∗ ty.shared (lft_intersect α κ) tid value ∗
          lft_tok G.atomicName qα α ∗ lft_tok G.atomicName qκ κ ∗ NonAtomicInvariant.own tid F }} := by
  iintro #HLft Hborrow Hα Hκ Hpool
  iapply fupd_wp
  imod refmut_share α ty κ tid l qκ ⊤ CoPset.subseteq_top $$ HLft Hborrow Hκ with ⟨Hshared, Hκ⟩
  imodintro
  iapply wp_refmut_read_shared α κ ty tid l qα qκ F $$ HLft Hshared Hα Hκ Hpool

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
