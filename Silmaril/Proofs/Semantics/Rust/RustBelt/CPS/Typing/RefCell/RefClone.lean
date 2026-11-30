module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Clone.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderRelease
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderState
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Acquire.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell Shared
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

private theorem fixed_value (v : Value) (name : String) (arg : Expr) :
    v.toExpr.subst name arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value refCloneBody refCloneReadCountPtr
  refCloneIncrement refCloneAlloc refCloneCopy refCloneReturn
  productOffsetPath memcpyExpr newExpr deleteExpr Expr.Closed Expr.isClosed Expr.areClosed
  Expr.letIn Expr.substBinder Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

private theorem fragment_pool : (↑refcellRefN : CoPset) ⊆ (⊤ : CoPset) \ ↑refcellInvN := by
  have disjoint : refcellRefN ## refcellInvN :=
    ndot_ne_disjoint refcellN (x := "ref") (y := "inv") (by decide)
  intro i h
  rw [LawfulSet.mem_diff]
  exact ⟨CoPset.subseteq_top i h, fun bad => disjoint i ⟨h, bad⟩⟩

variable [ElemG GF (constOF RefCellGhost)]

/-- The original fragment identifies the reading state. The real store adds
one reader and the authority issues a separate token and count fragment. -/
theorem wp_ref_clone_increment (tid : NaInvPoolName) (l : Location) (γ : GName)
    (δ ν : Lft) (original : PackedType GF) (p : Qp)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ ▷ refcellInvariant tid l γ δ original -∗ ▷ readerFragment γ ν p oneReader -∗
      (refcellInvariant tid l γ δ original -∗ readerFragment γ ν p oneReader -∗
        (∃ q : Qp, lft_tok G.atomicName q ν ∗ readerFragment γ ν q oneReader) -∗
        WP tail {{ post }}) -∗ WP (refCloneIncrement (.lit (.loc l)) tail) {{ post }} := by
  iintro Hinv Hfrag Hnext
  iunfold refcellInvariant at Hinv
  icases Hinv with ⟨%s, Hcount, Hauth, Hstate⟩
  have reading : iprop(countAuthority (GF := GF) γ s ∗ readerFragment γ ν p oneReader) ⊢
      ⌜∃ q n, s = readingState ν q n⌝ := by
    iintro ⟨Hauth, Hfrag⟩
    ihave %state := reader_matches_authority γ s ν p $$ Hauth Hfrag
    ipureintro
    rcases state with same | ⟨r, n, same⟩
    · exact ⟨p, oneReader, same⟩
    · exact ⟨p + r, oneReader + n, same⟩
  iapply fupd_wp
  ihave Hboth := later_sep.mpr $$ [$Hauth $Hfrag]
  icases persistent_entails_right (later_mono reading) $$ Hboth with ⟨Hreading, Hboth⟩
  imod Hreading with %state
  obtain ⟨q, n, rfl⟩ := state
  icases later_sep.mp $$ Hboth with ⟨Hauth, Hfrag⟩
  let z := stateCount (readingState ν q n)
  let after := Expr.letIn .anon
    (.write .na1 (.lit (.loc l)) (.binOp .plus (.var "n") (.lit (.int 1)))) tail
  have tailAtN : tail.Closed ["n"] := closed_weaken _ closed (by simp)
  have afterClosed : after.Closed ["n"] := by simp [after, tailAtN]
  imodintro
  isimp only [show refCloneIncrement (.lit (.loc l)) tail =
    .letIn (.named "n") (.read .na1 (.lit (.loc l))) after from rfl]
  iapply wp_spawn_let (.named "n") _ after afterClosed
  ihave Hread := wp_read_na (GF := GF) ⊤ l 1 (.lit (.int z)) $$ Hcount
  iapply wp_wand $$ Hread
  iintro %v ⟨%eq, Hcount⟩
  subst v
  inext
  have fixedTail : tail.subst "n" (.lit (.int z)) = tail :=
    subst_eq_self_of_closed _ _ _ closed (by simp)
  have inst : Expr.substBinder (.named "n") (Value.lit (.int z)).toExpr after =
      .letIn .anon (.write .na1 (.lit (.loc l)) (.binOp .plus (.lit (.int z)) (.lit (.int 1)))) tail := by
    simp [after, show (Value.lit (.int z)).toExpr = Expr.lit (.int z) from rfl, fixedTail]
  isimp only [inst]
  iapply wp_spawn_let .anon _ tail closed
  ihave Hwrite := wp_reader_count_store l .plus z 1 (z + 1)
    (fun _ => .plus ..) (fun _ _ h => by cases h; rfl) $$ [Hcount]
  · iapply later_intro $$ Hcount
  iapply wp_wand $$ Hwrite
  iintro %_ Hcount
  inext
  iunfold Expr.substBinder
  iapply fupd_wp
  imod refcell_reader_add tid l γ δ ν original q n ⊤ $$ Hcount Hauth Hstate with ⟨%r, Hinv, Hloan⟩
  imodintro
  iapply Hnext $$ Hinv Hfrag [Hloan]
  iunfold sharedReaderLoan at Hloan
  icases Hloan with ⟨_, Hν, Hnew⟩
  iexists r
  iframe Hν Hnew

private theorem wp_ref_clone_alloc (β : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (guard value count : Location) (q : Qp)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗
      mapstoVec guard q [.lit (.loc value), .lit (.loc count)] -∗
      refOwnership β ty tid [.lit (.loc value), .lit (.loc count)] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗
        mapstoVec guard q [.lit (.loc value), .lit (.loc count)] -∗ packedBox (refType β ty) tid [r] -∗
        WP (refCloneReturn k.toExpr x.toExpr r.toExpr) {{ post }}) -∗
      WP (refCloneAlloc k.toExpr x.toExpr (.lit (.loc guard))) {{ post }} := by
  let tail := refCloneCopy k.toExpr x.toExpr (.lit (.loc guard)) (.var "r")
  let vs : List Value := [.lit (.loc value), .lit (.loc count)]
  iintro #HLft Hpool Hsrc Hown Hnext
  ihave #HE : externalCtx (GF := GF) [] $$ []
  · iunfold externalCtx
    itrivial
  iunfold refCloneAlloc
  iapply wp_new_then [] [] tid 2 tail (by simp [tail]) post $$ HLft HE Hpool [] [Hsrc Hown Hnext]
  · iunfold localCtx
    itrivial
  iintro %r Hpool _ Hr
  cases r
  case' lit literal => cases literal
  case lit.loc dst =>
    let rv : Value := .lit (.loc dst)
    let finish := refCloneReturn k.toExpr x.toExpr rv.toExpr
    have inst : tail.subst "r" (Value.lit (.loc dst)).toExpr =
        .letIn .anon (memcpyExpr (.lit (.loc dst)) (.lit (.int 2)) (.lit (.loc guard))) finish := by
      simp [tail, finish, rv, show (Value.lit (.loc dst)).toExpr = Expr.lit (.loc dst) from rfl]
    isimp only [inst]
    iunfold boxOwnership at Hr
    icases Hr with ⟨⟨%old, Hdst, Hsize⟩, Hfree⟩
    iapply fupd_wp
    iunfold uninitOwnership at Hsize
    imod Hsize with %size
    imod Hdst with Hdst
    imodintro
    iapply wp_copy_then 2 dst guard q old vs size rfl finish (by simp [finish]) post $$
      Hdst Hsrc [Hfree Hpool Hown Hnext]
    iintro Hdst Hsrc
    iapply Hnext $$ %rv Hpool Hsrc [Hdst Hfree Hown]
    isimp only [rv, show packedBox (refType β ty) = boxOwnership 2 (refOwnership β ty) from rfl,
      boxOwnership]
    isplitr [Hfree]
    · inext
      iexists vs
      iframe Hdst Hown
    · iexact Hfree
  all_goals
    iunfold boxOwnership at Hr
    icases Hr with ⟨⟩

private theorem wp_ref_clone_shared (α β : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (guard : Location) (a b : Qp) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ refShared β ty α tid guard -∗ lft_tok G.atomicName a α -∗ lft_tok G.atomicName b β -∗
      NonAtomicInvariant.own tid ⊤ -∗
      (∀ r : Value, lft_tok G.atomicName a α -∗ lft_tok G.atomicName b β -∗
        NonAtomicInvariant.own tid ⊤ -∗ packedBox (refType β ty) tid [r] -∗
        WP (refCloneReturn k.toExpr x.toExpr r.toExpr) {{ post }}) -∗
      WP (refCloneReadCountPtr k.toExpr x.toExpr (.lit (.loc guard))) {{ post }} := by
  iintro #HLft Hshared Hα Hβ Hpool Hnext
  iunfold refShared at Hshared
  icases Hshared with ⟨%ν, %p, %γ, %δ, %original, %value, %count,
    _, Hcells, Hshr, Hβδ, Hview, #HfragView⟩
  let vs : List Value := [.lit (.loc value), .lit (.loc count)]
  let P := fun q => mapstoVec (GF := GF) guard q vs
  letI : Fractional P := mapstoVec_fractional guard vs
  have halves := (lft_tok_fractional (GF := GF) G.atomicName α).fractional a.half a.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Hα with ⟨Hα, Hreserve⟩
  iapply fupd_wp
  imod frac_bor_acc α P a.half ⊤ CoPset.subseteq_top $$ HLft Hcells Hα with
    ⟨%q, Hcells, HrestoreVec⟩
  have vec : P q = iprop(mapsto guard q (.lit (.loc value)) ∗
      mapstoVec (guard.shift 1) q [.lit (.loc count)]) := rfl
  have one : mapstoVec (GF := GF) (guard.shift 1) q [.lit (.loc count)] =
      iprop(mapsto (guard.shift 1) q (.lit (.loc count)) ∗ True) := rfl
  isimp only [vec, one] at Hcells
  icases later_sep.mp $$ Hcells with ⟨Hvalue, Htail⟩
  icases later_sep.mp $$ Htail with ⟨Hcount, _⟩
  imodintro
  let addr := productOffsetPath (.lit (.loc guard)) 1
  let alloc := refCloneAlloc k.toExpr x.toExpr (.lit (.loc guard))
  let tail := refCloneIncrement (.var "rc") alloc
  let loaded : Value → IProp GF := fun v =>
    iprop(▷ WP (Expr.substBinder (.named "rc") v.toExpr tail) {{ post }})
  have bind : WP addr {{ w, WP (Expr.read .na1 w.toExpr) {{ loaded }} }} ⊢
      WP (Expr.read .na1 addr) {{ loaded }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  isimp only [show refCloneReadCountPtr k.toExpr x.toExpr (.lit (.loc guard)) =
    Expr.letIn (.named "rc") (.read .na1 addr) tail from rfl]
  iapply wp_spawn_let (.named "rc") _ tail (by simp [tail, alloc])
  iapply bind
  ihave Hpath := wp_eval_path (GF := GF) ⊤ addr (.lit (.loc (guard.shift 1))) rfl
  iapply wp_wand $$ Hpath
  iintro %v %eq
  subst v
  isimp only [Value.toExpr]
  ihave Hread := wp_read_na (GF := GF) ⊤ (guard.shift 1) q (.lit (.loc count)) $$ Hcount
  iapply wp_wand $$ Hread
  iintro %v ⟨%eq, Hcount⟩
  subst v
  iunfold loaded
  inext
  have inst : Expr.substBinder (.named "rc") (Value.lit (.loc count)).toExpr tail =
      refCloneIncrement (.lit (.loc count)) alloc := by
    simp [tail, alloc, show (Value.lit (.loc count)).toExpr = Expr.lit (.loc count) from rfl]
  isimp only [inst]
  iapply fupd_wp
  ihave #Hview := Hview
  ihave #Hβδ := Hβδ
  imod lft_incl_acc G.atomicName β δ b ⊤ CoPset.subseteq_top $$ Hβδ Hβ with ⟨%r, Hδ, Hrestoreβ⟩
  imod na_bor_acc δ tid refcellInvN (refcellInvariant tid count γ δ original) r ⊤ ⊤
    CoPset.subseteq_top CoPset.subseteq_top CoPset.subseteq_top $$ HLft Hview Hδ Hpool with
    ⟨Hinv, Hpool, HcloseInv⟩
  imod na_bor_acc α tid refcellRefN (readerFragment γ ν p oneReader) a.half ⊤ (⊤ \ ↑refcellInvN)
    CoPset.subseteq_top CoPset.subseteq_top fragment_pool $$ HLft HfragView Hreserve Hpool with
    ⟨Hfrag, Hpool, HcloseFrag⟩
  imodintro
  iapply wp_ref_clone_increment tid count γ δ ν original p alloc (by simp [alloc]) post $$
    Hinv Hfrag [Hpool HcloseFrag HcloseInv Hrestoreβ Hshr Hvalue Hcount HrestoreVec Hnext]
  iintro Hinv Hfrag ⟨%new, HnewTok, HnewFrag⟩
  iapply fupd_wp
  imod HcloseFrag $$ [Hfrag] Hpool with ⟨Hreserve, Hpool⟩
  · iapply later_intro $$ Hfrag
  imod HcloseInv $$ [Hinv] Hpool with ⟨Hδ, Hpool⟩
  · iapply later_intro $$ Hinv
  imod Hrestoreβ $$ Hδ with Hβ
  imodintro
  ihave Hnew : refOwnership β ty tid vs $$ [Hshr HnewTok HnewFrag]
  · isimp only [vs, refOwnership, refView]
    iexists ν, new, γ, δ, original
    iframe Hshr Hβδ Hview HnewTok HnewFrag
  have shape : mapstoVec (GF := GF) guard q [.lit (.loc value), .lit (.loc count)] =
      iprop(mapsto guard q (.lit (.loc value)) ∗ mapsto (guard.shift 1) q (.lit (.loc count)) ∗ True) := rfl
  isimp only [alloc]
  iapply wp_ref_clone_alloc β ty tid guard value count q k x post $$
    HLft Hpool [Hvalue Hcount] [Hnew] [Hβ Hreserve HrestoreVec Hnext]
  · isimp only [shape]
    iframe Hvalue Hcount
  · isimp only [vs] at Hnew
    iexact Hnew
  iintro %dst Hpool Hcells Hbox
  iapply fupd_wp
  imod HrestoreVec $$ [Hcells] with Hα
  · iapply later_intro
    isimp only [P, vs]
    iexact Hcells
  imodintro
  ihave Hα := halves.mpr $$ [$Hα $Hreserve]
  iapply Hnext $$ %dst Hα Hβ Hpool Hbox

private theorem wp_ref_clone_body (E : ExternalCtx) (L : LocalCtx) (α β : Lft) (ty : PackedType GF)
    (aliveA : LocalLifetimeAlive (GF := GF) E L α) (aliveB : LocalLifetimeAlive (GF := GF) E L β)
    (tid : NaInvPoolName) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (sharedRef α (refType β ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refType β ty) tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refCloneBody k.toExpr x.toExpr) {{ post }} := by
  let src := sharedRef α (refType β ty)
  let after := refCloneReadCountPtr k.toExpr x.toExpr (.var "x'")
  iintro #HLft #HE Hpool HL Hx Hret
  isimp only [show packedBox (sharedRef α (refType β ty)) = boxOwnership 1 src.own from rfl] at Hx
  iunfold refCloneBody
  iapply wp_load_single_box_then src.own (owned_size src) tid x "x'" after (by simp [after]) post $$
    Hx [Hpool HL Hret]
  iintro %v Href Hspent
  have shape : src.own tid [v] = shrOwnership ((refType β ty).shared α) tid [v] := rfl
  isimp only [shape] at Href
  cases v
  case' lit literal => cases literal
  case lit.loc l =>
    have shape : shrOwnership ((refType β ty).shared α) tid [.lit (.loc l)] =
        refShared β ty α tid l := rfl
    isimp only [shape] at Href
    have inst : after.subst "x'" (Value.lit (.loc l)).toExpr =
        refCloneReadCountPtr k.toExpr x.toExpr (.lit (.loc l)) := by
      simp [after, show (Value.lit (.loc l)).toExpr = Expr.lit (.loc l) from rfl]
    isimp only [inst]
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    icases (local_ctx_half 1 L).mp $$ HL with ⟨HA, HB⟩
    imod aliveA ⊤ (1 : Qp).half CoPset.subseteq_top $$ HE HA with ⟨%a, Hα, HcloseA⟩
    imod aliveB ⊤ (1 : Qp).half CoPset.subseteq_top $$ HE HB with ⟨%b, Hβ, HcloseB⟩
    imodintro
    iapply wp_ref_clone_shared α β ty tid l a b k x post $$
      HLft Href Hα Hβ Hpool [Hspent Hret HcloseA HcloseB]
    iintro %r Hα Hβ Hpool Hbox
    iapply fupd_wp
    imod HcloseA $$ Hα with HA
    imod HcloseB $$ Hβ with HB
    ihave HL := (local_ctx_half 1 L).mpr $$ [$HA $HB]
    isimp only [local_ctx_at_one L] at HL
    imodintro
    let jump := Expr.app k.toExpr [r.toExpr]
    iunfold refCloneReturn
    iapply wp_delete_then E L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1)
      x jump (by simp [jump]) post $$ HLft HE Hpool HL Hspent [Hret Hbox]
    iintro Hpool HL
    iapply Hret $$ %r Hpool HL Hbox
  all_goals
    iunfold shrOwnership at Href
    icases Href with ⟨⟩

omit [ElemG GF (constOF RefCellGhost)] in
private theorem clone_subst (k x : Value) :
    (refCloneBody (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refClone, k, x] =
        some (refCloneBody k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem wp_ref_clone_call (E : ExternalCtx) (L : LocalCtx) (α β : Lft) (ty : PackedType GF)
    (aliveA : LocalLifetimeAlive (GF := GF) E L α) (aliveB : LocalLifetimeAlive (GF := GF) E L β)
    (tid : NaInvPoolName) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (sharedRef α (refType β ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refType β ty) tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refClone.toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  have beta : (▷ WP (refCloneBody k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app refClone.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] _ refClone.closed [k, x] (clone_subst k x) post
  iintro HLft HE Hpool HL Hx Hret
  iapply beta
  inext
  iapply wp_ref_clone_body E L α β ty aliveA aliveB tid k x post $$ HLft HE Hpool HL Hx Hret

theorem ref_clone_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refClone (functionOwnership (refCloneParams ty wf)) := by
  let fp := refCloneParams ty wf
  let params := Vector.singleton (.named "x" : Binder)
  let body := refCloneBody (.var "return") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) := refClone.closed
  have checked (ab : Lft × Lft) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp ab).external κ) [(κ, [])] [returnCont κ k (packedBox (fp ab).result)]
        (functionInputs (fp ab) args) (functionBody .anon (.named "return") params body closed k args) := by
    obtain ⟨α, β⟩ := ab
    let x := args[0]
    have single : args = Vector.singleton x := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values := congrArg Vector.toList single
    let source := packedBox (sharedRef α (refType β ty))
    let target := packedBox (refType β ty)
    have input : functionInputs (fp (α, β)) args = [.hasty x.toExpr source] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args =
        refCloneBody k.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (clone_subst k x)
    let E := (fp (α, β)).external κ
    let ret := returnCont (GF := GF) κ k target
    have memA : (κ, α) ∈ E := by simp [E, fp, refCloneParams, cellUnaryParams, sharedRefWf, ty_outlives_E]
    have memB : (κ, β) ∈ E := by simp [E, fp, refCloneParams, cellUnaryParams, refWf, ty_outlives_E]
    rw [reduced, input]
    change ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr source] (refCloneBody k.toExpr x.toExpr)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HK Hx
    ihave Hx := (type_ctx_value tid x source).mp $$ Hx
    iapply wp_ref_clone_body E [(κ, [])] α β ty (cell_alive_of_external E α κ memA)
      (cell_alive_of_external E β κ memB) tid k x (fun _ => iprop(True)) $$ HLft HE Hpool HL Hx [HK]
    iintro %r Hpool HL Hr
    have jump : ⊢ typedBody E [(κ, [])] [ret] [.hasty r.toExpr target] (.app k.toExpr [r.toExpr]) :=
      typed_body_jump E [ret] ret (Vector.singleton r) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HK [Hr]
    iapply (type_ctx_value tid r target).mpr $$ Hr
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal refClone.toExpr refClone from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid refClone (functionOwnership fp)).mpr
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [refClone] at typed
  iapply typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
