module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Deref.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Shared
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

theorem wp_ref_deref_read (α β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) :
    ⊢ lftCtx -∗ lft_incl G.atomicName α β -∗ refShared β ty α tid l -∗
      lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        (sharedRef α ty).own tid [v] ∗ lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid F }} := by
  iunfold refShared
  iintro #HLft #Hαβ ⟨%ν, %p, %γ, %δ, %original, %value, %count, #Hαν, Hcells, Hshr, _, _, _⟩ Htok Hpool
  let pointers : List Value := [.lit (.loc value), .lit (.loc count)]
  let P := fun r => mapstoVec (GF := GF) l r pointers
  letI : Fractional P := mapstoVec_fractional l pointers
  iapply fupd_wp
  imod frac_bor_acc α P q ⊤ CoPset.subseteq_top $$ HLft Hcells Htok with ⟨%r, Hcells, Hclose⟩
  have vector : P r = iprop(mapsto l r (.lit (.loc value)) ∗
      mapstoVec (l.shift 1) r [.lit (.loc count)]) := rfl
  isimp only [vector] at Hcells
  icases later_sep.mp $$ Hcells with ⟨Hvalue, Hcount⟩
  imodintro
  iapply wp_fupd
  ihave Hread := wp_read_na (GF := GF) ⊤ l r (.lit (.loc value)) $$ Hvalue
  have step := wp_frame_step_l' (s := .NotStuck) (E₁ := ⊤) (E₂ := ⊤)
    (e := Expr.read .na1 (.lit (.loc l))) (R := ty.shared (lft_intersect β ν) tid value)
    (Φ := fun w => iprop(⌜w = .lit (.loc value)⌝ ∗ mapsto l r (.lit (.loc value))))
    rfl LawfulSet.subset_refl
  ihave Hread := step $$ [$Hshr $Hread]
  iapply wp_wand $$ Hread
  iintro %v ⟨Hshr, %eq, Hvalue⟩
  subst v
  imod Hclose $$ [Hvalue Hcount] with Htok
  · inext
    isimp only [vector]
    iframe Hvalue Hcount
  imodintro
  iframe Htok Hpool
  have own : (sharedRef α ty).own tid [.lit (.loc value)] = ty.shared α tid value := rfl
  isimp only [own]
  ihave #Hshort := lft_incl_glb G.atomicName α β ν $$ Hαβ Hαν
  iapply Packed.shared_shorten ty (lft_intersect β ν) α tid value $$ Hshort Hshr

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refmut_deref_read (α β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) :
    ⊢ lftCtx -∗ lft_incl G.atomicName α β -∗ refmutShared β ty α tid l -∗
      lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        (sharedRef α ty).own tid [v] ∗ lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid F }} := by
  iintro #HLft #Hαβ Hshared Htok Hpool
  have halves := (lft_tok_fractional (GF := GF) G.atomicName α).fractional q.half q.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Htok with ⟨Hα, Hreserve⟩
  iapply fupd_wp
  imod lft_incl_acc G.atomicName α β q.half ⊤ CoPset.subseteq_top $$ Hαβ Hreserve with
    ⟨%p, Hβ, Hreturn⟩
  imodintro
  iapply wp_fupd
  ihave Hread := wp_refmut_read_shared β α ty tid l p q.half F $$ HLft Hshared Hβ Hα Hpool
  iapply wp_wand $$ Hread
  iintro %v ⟨%value, %eq, Hshr, Hβ, Hα, Hpool⟩
  subst v
  imod Hreturn $$ Hβ with Hreserve
  ihave Htok := halves.mpr $$ [$Hα $Hreserve]
  imodintro
  iframe Htok Hpool
  have own : (sharedRef α ty).own tid [.lit (.loc value)] = ty.shared α tid value := rfl
  isimp only [own]
  ihave #Hshort := lft_incl_glb G.atomicName α β α $$ Hαβ []
  · iapply lft_incl_refl
  iapply Packed.shared_shorten ty (lft_intersect β α) α tid value $$ Hshort Hshr

theorem wp_refmut_derefmut_read (α β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) :
    ⊢ lftCtx -∗ lft_incl G.atomicName α β -∗
      bor G.atomicName G.intersectionName α (ownedCells l (refmutOwnership β ty) tid) -∗
      lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗
      WP (Expr.read .na1 (.lit (.loc l))) {{ v,
        (Shared.UniqueRef.packedUniqueRef α ty).own tid [v] ∗
          lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid F }} := by
  iintro #HLft #Hαβ Hguard Htok Hpool
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  iapply fupd_wp
  imod refmut_borrow_parts β ty α tid l q ⊤ CoPset.subseteq_top $$ HLft Hguard Htok with
    ⟨%value, %count, %ν, Hcells, Hnested, #Hαν, Htok⟩
  let ptr := mapsto (GF := GF) l 1 (.lit (.loc value))
  let rest := mapstoVec (GF := GF) (l.shift 1) 1 [.lit (.loc count)]
  let payload := ownedCells value ty.own tid
  have vector : mapstoVec (GF := GF) l 1 [.lit (.loc value), .lit (.loc count)] = iprop(ptr ∗ rest) := rfl
  isimp only [vector] at Hcells
  imod bor_sep G.atomicName G.intersectionName α ptr rest ⊤ CoPset.subseteq_top $$
    Hctx Hcells with ⟨Hptr, _⟩
  imod bor_acc G.atomicName G.intersectionName α ptr q ⊤ CoPset.subseteq_top $$
    Hctx Hptr Htok with ⟨Hptr, Hclose⟩
  let joint := lft_intersect (lft_intersect β ν) α
  ihave Hstep := bor_unnest G.atomicName G.intersectionName (lft_intersect β ν) α payload
    ⊤ CoPset.subseteq_top $$ Hctx Hnested
  imodintro
  iapply wp_fupd
  ihave Hread := wp_read_na (GF := GF) ⊤ l 1 (.lit (.loc value)) $$ Hptr
  have step := wp_frame_step_l (s := .NotStuck) (E₁ := ⊤) (E₂ := ⊤)
    (e := Expr.read .na1 (.lit (.loc l))) (R := bor G.atomicName G.intersectionName joint payload)
    (Φ := fun w => iprop(⌜w = .lit (.loc value)⌝ ∗ ptr)) rfl LawfulSet.subset_refl
  ihave Hread := step $$ [$Hstep $Hread]
  iapply wp_wand $$ Hread
  iintro %v ⟨Hloan, %eq, Hptr⟩
  subst v
  imod Hclose $$ [Hptr] with ⟨_, Htok⟩
  · iapply later_intro $$ Hptr
  imodintro
  iframe Htok Hpool
  ihave #Hinner := lft_incl_glb G.atomicName α β ν $$ Hαβ Hαν
  ihave #Hshort := lft_incl_glb G.atomicName α (lft_intersect β ν) α $$ Hinner []
  · iapply lft_incl_refl
  have own : (Shared.UniqueRef.packedUniqueRef α ty).own tid [.lit (.loc value)] =
      bor G.atomicName G.intersectionName α payload := rfl
  isimp only [own]
  iapply bor_shorten G.atomicName G.intersectionName α joint payload $$ Hshort Hloan

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
