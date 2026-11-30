module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Owned.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell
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

attribute [local simp] closed_value_at fixed_value refcellOwnedReturn refcellNewInitialize
  refcellIntoInnerCopy refcellNewBody refcellIntoInnerBody deleteExpr newExpr memcpyExpr productOffsetPath
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private theorem box_location (n : Nat) (own : Ownership GF) (tid : NaInvPoolName) (p : Value) :
    boxOwnership n own tid [p] ⊢ ⌜∃ l : Location, p = .lit (.loc l)⌝ := by
  cases p
  case' lit literal => cases literal
  case lit.loc l => exact pure_intro ⟨l, rfl⟩
  all_goals exact false_elim

private def boxDisposal (l : Location) : Nat → IProp GF
  | 0 => iprop(True)
  | n + 1 => freeable l 1 (n + 1)

private theorem box_at (n : Nat) (own : Ownership GF) (tid : NaInvPoolName) (l : Location) :
    boxOwnership n own tid [.lit (.loc l)] =
      iprop((▷ ∃ vs, mapstoVec l 1 vs ∗ own tid vs) ∗ ▷ boxDisposal l n) := rfl

private theorem box_cells (n : Nat) (own : Ownership GF) (tid : NaInvPoolName)
    (l : Location) (vs : List Value) :
    ⊢ mapstoVec l 1 vs -∗ ▷ own tid vs -∗ ▷ boxDisposal l n -∗ boxOwnership n own tid [.lit (.loc l)] := by
  iintro Hcells Hown Hfree
  isimp only [box_at]
  iframe Hfree
  inext
  iexists vs
  iframe Hcells Hown

private theorem spent_box (n : Nat) (tid : NaInvPoolName) (l : Location) (vs : List Value)
    (sized : vs.length = n) :
    ⊢ mapstoVec l 1 vs -∗ ▷ boxDisposal l n -∗ boxOwnership n (uninitOwnership n) tid [.lit (.loc l)] := by
  iintro Hcells Hfree
  iapply box_cells n (uninitOwnership n) tid l vs $$ Hcells [] Hfree
  inext
  iunfold uninitOwnership
  ipureintro
  exact sized

private theorem wp_owned_copy (n : Nat) (dst src : Location) (d s : Expr)
    (dEval : evalPath d = some (.lit (.loc dst))) (sEval : evalPath s = some (.lit (.loc src)))
    (old vs : List Value) (dstSize : old.length = n) (srcSize : vs.length = n)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ mapstoVec dst 1 old -∗ mapstoVec src 1 vs -∗
      (mapstoVec dst 1 vs -∗ mapstoVec src 1 vs -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (memcpyExpr d (.lit (.int n)) s) tail) {{ post }} := by
  let size : Value := .lit (.int n)
  let destination : Value := .lit (.loc dst)
  let source : Value := .lit (.loc src)
  let next : Value → IProp GF := fun v => iprop(▷ WP (Expr.substBinder .anon v.toExpr tail) {{ post }})
  have bindDst : WP d {{ v, WP (memcpyExpr v.toExpr (.lit (.int n)) s) {{ next }} }} ⊢
      WP (memcpyExpr d (.lit (.int n)) s) {{ next }} :=
    wp_bind (EvContext.fill ([.appR memcpyFn [] [.lit (.int n), s]] : Context))
  have bindSrc : WP s {{ v, WP (memcpyExpr destination.toExpr (.lit (.int n)) v.toExpr) {{ next }} }} ⊢
      WP (memcpyExpr destination.toExpr (.lit (.int n)) s) {{ next }} :=
    wp_bind (EvContext.fill ([.appR memcpyFn [destination, size] []] : Context))
  iintro Hd Hs Htail
  iapply wp_spawn_let .anon _ tail closed
  iapply bindDst
  ihave Hpath := wp_eval_path (GF := GF) ⊤ d destination dEval
  iapply wp_wand $$ Hpath
  iintro %v %eq
  subst v
  iapply bindSrc
  ihave Hpath := wp_eval_path (GF := GF) ⊤ s source sEval
  iapply wp_wand $$ Hpath
  iintro %v %eq
  subst v
  isimp only [show destination.toExpr = Expr.lit (.loc dst) from rfl,
    show source.toExpr = Expr.lit (.loc src) from rfl]
  ihave Hcopy := wp_memcpy (GF := GF) ⊤ dst src old vs 1 n
    (congrArg Int.ofNat dstSize) (congrArg Int.ofNat srcSize) $$ [$Hd $Hs]
  iapply wp_wand $$ Hcopy
  iintro %_ ⟨_, Hd, Hs⟩
  iunfold next
  inext
  iunfold Expr.substBinder
  iapply Htail $$ Hd Hs

private theorem wp_zero_count (l : Location) (old : Value) (tail : Expr) (closed : tail.Closed [])
    (post : Value → IProp GF) :
    ⊢ mapsto l 1 old -∗ (mapsto l 1 (.lit (.int 0)) -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (.write .na1 (productOffsetPath (.lit (.loc l)) 0) (.lit (.int 0))) tail)
        {{ post }} := by
  let addr := productOffsetPath (.lit (.loc l)) 0
  let zero := Expr.lit (.int 0)
  let next : Value → IProp GF := fun v => iprop(▷ WP (Expr.substBinder .anon v.toExpr tail) {{ post }})
  have shift : l.shift 0 = l := by cases l; simp [Location.shift]
  have ev : evalPath addr = some (.lit (.loc l)) := by
    change some (Value.lit (.loc (l.shift 0))) = _
    rw [shift]
  have bind : WP addr {{ v, WP (Expr.write .na1 v.toExpr zero) {{ next }} }} ⊢
      WP (Expr.write .na1 addr zero) {{ next }} :=
    wp_bind (EvContext.fill ([.writeL .na1 zero] : Context))
  iintro Hcount Htail
  iapply wp_spawn_let .anon _ tail closed
  iapply bind
  ihave Haddr := wp_eval_path (GF := GF) ⊤ addr (.lit (.loc l)) ev
  iapply wp_wand $$ Haddr
  iintro %v %eq
  subst v
  isimp only [Value.toExpr]
  ihave Hwrite := wp_write_na ⊤ l old (show zero.toValue = some (.lit (.int 0)) from rfl) $$ [Hcount]
  · iapply later_intro $$ Hcount
  iapply wp_wand $$ Hwrite
  iintro %_ ⟨_, Hcount⟩
  iunfold next
  inext
  iunfold Expr.substBinder
  iapply Htail $$ Hcount

private theorem wp_owned_return (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (size : Nat) (target : PackedType GF) (k x r : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership size (uninitOwnership size) tid [x] -∗ packedBox target tid [r] -∗
      (∀ v : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox target tid [v] -∗
        WP (Expr.app k.toExpr [v.toExpr]) {{ post }}) -∗
      WP (refcellOwnedReturn size k.toExpr x.toExpr r.toExpr) {{ post }} := by
  let tail := Expr.app k.toExpr [r.toExpr]
  iintro #HLft #HE Hpool HL Hspent Hresult Hret
  iunfold refcellOwnedReturn
  iapply wp_delete_then E L tid size (uninitOwnership size) (uninit_ownership_has_size size)
    x tail (by simp [tail]) post $$ HLft HE Hpool HL Hspent [Hresult Hret]
  iintro Hpool HL
  iapply Hret $$ %r Hpool HL Hresult

variable [ElemG GF (constOF RefCellGhost)]

private theorem wp_refcell_new_initialize (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x r : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox ty tid [x] -∗ boxOwnership (ty.size + 1) (uninitOwnership (ty.size + 1)) tid [r] -∗
      (∀ v : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refcellType ty) tid [v] -∗
        WP (Expr.app k.toExpr [v.toExpr]) {{ post }}) -∗
      WP (refcellNewInitialize ty.size k.toExpr x.toExpr r.toExpr) {{ post }} := by
  iintro #HLft #HE Hpool HL Hx Hr Hret
  iunfold packedBox at Hx
  icases persistent_entails_right (box_location ty.size ty.own tid x) $$ Hx with ⟨%src, Hx⟩
  obtain ⟨src, rfl⟩ := src
  icases persistent_entails_right (box_location (ty.size + 1) _ tid r) $$ Hr with ⟨%dst, Hr⟩
  obtain ⟨dst, rfl⟩ := dst
  isimp only [box_at] at Hx Hr
  icases Hx with ⟨⟨%vs, Hsrc, Hown⟩, HsrcFree⟩
  icases Hr with ⟨⟨%old, Hdst, Hsize⟩, HdstFree⟩
  iapply fupd_wp
  iunfold uninitOwnership at Hsize
  imod Hsize with %dstSize
  icases persistent_entails_right (later_mono (owned_size ty tid vs)) $$ Hown with ⟨Hsize, Hown⟩
  imod Hsize with %srcSize
  cases old with
  | nil => simp at dstSize
  | cons head old =>
    have dstSize : old.length = ty.size := by simpa using dstSize
    have dstCells : mapstoVec (GF := GF) dst 1 (head :: old) =
        iprop(mapsto dst 1 head ∗ mapstoVec (dst.shift 1) 1 old) := rfl
    isimp only [dstCells] at Hdst
    icases later_sep.mp $$ Hdst with ⟨Hcount, Hdst⟩
    imod Hcount with Hcount
    imod Hdst with Hdst
    imod Hsrc with Hsrc
    imodintro
    let x : Value := .lit (.loc src)
    let r : Value := .lit (.loc dst)
    let d := productOffsetPath r.toExpr 1
    let tail := refcellOwnedReturn ty.size k.toExpr x.toExpr r.toExpr
    let copy := Expr.letIn .anon (memcpyExpr d (.lit (.int ty.size)) x.toExpr) tail
    have code : refcellNewInitialize ty.size k.toExpr x.toExpr r.toExpr =
        .letIn .anon (.write .na1 (productOffsetPath (.lit (.loc dst)) 0) (.lit (.int 0))) copy := rfl
    isimp only [show (Value.lit (.loc src)).toExpr = x.toExpr from rfl,
      show (Value.lit (.loc dst)).toExpr = r.toExpr from rfl, code]
    iapply wp_zero_count dst head copy (by simp [copy, tail, d]) post $$
      Hcount [Hdst Hsrc Hown HdstFree HsrcFree Hpool HL Hret]
    iintro Hcount
    isimp only [copy]
    iapply wp_owned_copy ty.size (dst.shift 1) src d x.toExpr rfl rfl old vs dstSize srcSize
      tail (by simp [tail]) post $$ Hdst Hsrc [Hcount Hown HdstFree HsrcFree Hpool HL Hret]
    iintro Hdst Hsrc
    isimp only [tail]
    iapply wp_owned_return E L tid ty.size (refcellType ty) k x r post $$
      HLft HE Hpool HL [Hsrc HsrcFree] [Hcount Hdst Hown HdstFree] Hret
    · isimp only [x]
      iapply spent_box ty.size tid src vs srcSize $$ Hsrc HsrcFree
    · isimp only [r, packedBox, show (refcellType ty).size = ty.size + 1 from rfl]
      iapply box_cells (ty.size + 1) (refcellType ty).own tid dst (.lit (.int 0) :: vs) $$
        [Hcount Hdst] [Hown] HdstFree
      · isimp only [mapstoVec]
        iframe Hcount Hdst
      · inext
        isimp only [show (refcellType ty).own tid (.lit (.int 0) :: vs) =
          iprop(⌜(-1 : Int) ≤ 0⌝ ∗ ty.own tid vs) from rfl]
        iframe Hown
        ipureintro
        decide

private theorem refcell_payload_layout (ty : PackedType GF) (tid : NaInvPoolName) (vs : List Value) :
    (refcellType ty).own tid vs ⊢
      ∃ (count : Int) (payload : List Value), ⌜vs = .lit (.int count) :: payload⌝ ∗ ty.own tid payload := by
  change refcellOwnership ty tid vs ⊢ _
  cases vs with
  | nil => exact false_elim
  | cons v payload =>
    cases v
    case' lit literal => cases literal
    case lit.int z =>
      iunfold refcellOwnership
      iintro ⟨_, Hpayload⟩
      iexists z, payload
      iframe Hpayload
      ipureintro
      rfl
    all_goals exact false_elim

private theorem wp_refcell_inner_copy (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x r : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (refcellType ty) tid [x] -∗ boxOwnership ty.size (uninitOwnership ty.size) tid [r] -∗
      (∀ v : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [v] -∗
        WP (Expr.app k.toExpr [v.toExpr]) {{ post }}) -∗
      WP (refcellIntoInnerCopy ty.size k.toExpr x.toExpr r.toExpr) {{ post }} := by
  iintro #HLft #HE Hpool HL Hx Hr Hret
  isimp only [packedBox, show (refcellType ty).size = ty.size + 1 from rfl] at Hx
  icases persistent_entails_right (box_location (ty.size + 1) (refcellType ty).own tid x) $$ Hx with ⟨%src, Hx⟩
  obtain ⟨src, rfl⟩ := src
  icases persistent_entails_right (box_location ty.size _ tid r) $$ Hr with ⟨%dst, Hr⟩
  obtain ⟨dst, rfl⟩ := dst
  isimp only [box_at] at Hx Hr
  icases Hx with ⟨⟨%vs, Hsrc, Hown⟩, HsrcFree⟩
  icases Hr with ⟨⟨%old, Hdst, Hsize⟩, HdstFree⟩
  iapply fupd_wp
  iunfold uninitOwnership at Hsize
  imod Hsize with %dstSize
  ihave Hlayout := later_mono (refcell_payload_layout ty tid vs) $$ Hown
  icases Hlayout with ⟨%count, %payload, Heq, Hown⟩
  imod Heq with %eq
  subst vs
  icases persistent_entails_right (later_mono (owned_size ty tid payload)) $$ Hown with ⟨Hsize, Hown⟩
  imod Hsize with %srcSize
  have cells : mapstoVec (GF := GF) src 1 (.lit (.int count) :: payload) =
      iprop(mapsto src 1 (.lit (.int count)) ∗ mapstoVec (src.shift 1) 1 payload) := rfl
  isimp only [cells] at Hsrc
  icases later_sep.mp $$ Hsrc with ⟨Hcount, Hsrc⟩
  imod Hcount with Hcount
  imod Hsrc with Hsrc
  imod Hdst with Hdst
  imodintro
  let x : Value := .lit (.loc src)
  let r : Value := .lit (.loc dst)
  let source := productOffsetPath x.toExpr 1
  let tail := refcellOwnedReturn (ty.size + 1) k.toExpr x.toExpr r.toExpr
  have code : refcellIntoInnerCopy ty.size k.toExpr x.toExpr r.toExpr =
      .letIn .anon (memcpyExpr r.toExpr (.lit (.int ty.size)) source) tail := rfl
  isimp only [show (Value.lit (.loc src)).toExpr = x.toExpr from rfl,
    show (Value.lit (.loc dst)).toExpr = r.toExpr from rfl, code]
  iapply wp_owned_copy ty.size dst (src.shift 1) r.toExpr source rfl rfl old payload dstSize srcSize
    tail (by simp [tail]) post $$ Hdst Hsrc [Hcount Hown HdstFree HsrcFree Hpool HL Hret]
  iintro Hdst Hsrc
  isimp only [tail]
  iapply wp_owned_return E L tid (ty.size + 1) ty k x r post $$
    HLft HE Hpool HL [Hcount Hsrc HsrcFree] [Hown Hdst HdstFree] Hret
  · isimp only [x]
    iapply spent_box (ty.size + 1) tid src (.lit (.int count) :: payload) (by simp [srcSize]) $$
      [Hcount Hsrc] HsrcFree
    isimp only [cells]
    iframe Hcount Hsrc
  · isimp only [r, packedBox]
    iapply box_cells ty.size ty.own tid dst payload $$ Hdst Hown HdstFree

private theorem wp_refcell_new_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox ty tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refcellType ty) tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refcellNewBody ty.size k.toExpr x.toExpr) {{ post }} := by
  let tail := refcellNewInitialize ty.size k.toExpr x.toExpr (.var "r")
  iintro #HLft #HE Hpool HL Hx Hret
  iunfold refcellNewBody
  iapply wp_new_then E L tid (ty.size + 1) tail (by simp [tail]) post $$ HLft HE Hpool HL [Hx Hret]
  iintro %r Hpool HL Hr
  have inst : tail.subst "r" r.toExpr = refcellNewInitialize ty.size k.toExpr x.toExpr r.toExpr := by
    simp [tail]
  isimp only [inst]
  iapply wp_refcell_new_initialize E L tid ty k x r post $$ HLft HE Hpool HL Hx Hr Hret

private theorem wp_refcell_into_inner_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (refcellType ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refcellIntoInnerBody ty.size k.toExpr x.toExpr) {{ post }} := by
  let tail := refcellIntoInnerCopy ty.size k.toExpr x.toExpr (.var "r")
  iintro #HLft #HE Hpool HL Hx Hret
  iunfold refcellIntoInnerBody
  iapply wp_new_then E L tid ty.size tail (by simp [tail]) post $$ HLft HE Hpool HL [Hx Hret]
  iintro %r Hpool HL Hr
  have inst : tail.subst "r" r.toExpr = refcellIntoInnerCopy ty.size k.toExpr x.toExpr r.toExpr := by
    simp [tail]
  isimp only [inst]
  iapply wp_refcell_inner_copy E L tid ty k x r post $$ HLft HE Hpool HL Hx Hr Hret

private theorem new_subst (n : Nat) (k x : Value) :
    (refcellNewBody n (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refcellNew n, k, x] =
        some (refcellNewBody n k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

private theorem inner_subst (n : Nat) (k x : Value) :
    (refcellIntoInnerBody n (.var "return") (.var "x")).substValues
      [.anon, .named "return", .named "x"] [refcellIntoInner n, k, x] =
        some (refcellIntoInnerBody n k.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

omit [ElemG GF (constOF RefCellGhost)] in
private theorem owned_unary_type (source target : PackedType GF) (src : TyWf source) (dst : TyWf target)
    (body : Expr) (closed : body.Closed (Binder.names [.anon, .named "return", .named "x"]))
    (inst : Value → Value → Expr)
    (subst : ∀ k x : Value, body.substValues [.anon, .named "return", .named "x"]
      [.recursive .anon [.named "return", .named "x"] body closed, k, x] = some (inst k x))
    (exec : ∀ E L tid k x (post : Value → IProp GF),
      ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox source tid [x] -∗
        (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox target tid [r] -∗
          WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗ WP (inst k x) {{ post }}) :
    TypedVal (.recursive .anon [.named "return", .named "x"] body closed)
      (packedUnaryFunction (cellUnaryParams source target src dst)).own := by
  let sig := cellUnaryParams source target src dst
  let fp : Unit → FunctionParams GF 1 := fun _ => sig
  let params := Vector.singleton (.named "x" : Binder)
  let fn := Value.recursive .anon [.named "return", .named "x"] body closed
  have checked (_ : Unit) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody (sig.external κ) [(κ, [])] [returnCont κ k (packedBox sig.result)]
        (functionInputs sig args) (functionBody .anon (.named "return") params body closed k args) := by
    let x := args[0]
    have single : args = Vector.singleton x := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values := congrArg Vector.toList single
    have inputs : functionInputs sig args = [.hasty x.toExpr (packedBox source)] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args = inst k x := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (subst k x)
    rw [inputs, reduced]
    let E := sig.external κ
    let ret : ContCtxEntry GF := returnCont κ k (packedBox target)
    change ⊢ typedBody E [(κ, [])] [ret] [.hasty x.toExpr (packedBox source)] (inst k x)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HK Hx
    ihave Hx := (type_ctx_value tid x (packedBox source)).mp $$ Hx
    iapply exec E [(κ, [])] tid k x (fun _ => iprop(True)) $$ HLft HE Hpool HL Hx [HK]
    iintro %r Hpool HL Hr
    have jump : ⊢ typedBody E [(κ, [])] [ret] [.hasty r.toExpr (packedBox target)]
        (.app k.toExpr [r.toExpr]) :=
      typed_body_jump E [ret] ret (Vector.singleton r) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HK [Hr]
    iapply (type_ctx_value tid r (packedBox target)).mpr $$ Hr
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal fn.toExpr fn from ⟨rfl⟩)
  iframe Hpool HL
  have own : (packedUnaryFunction (cellUnaryParams source target src dst)).own = functionOwnership fp := rfl
  isimp only [show Value.recursive .anon [.named "return", .named "x"] body closed = fn from rfl, own]
  iapply (type_ctx_value tid fn (functionOwnership fp)).mpr
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [fn] at typed
  iapply typed

theorem refcell_new_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal (refcellNew ty.size) (packedUnaryFunction (refcellNewParams ty wf)).own :=
  owned_unary_type ty (refcellType ty) wf (refcellWf ty wf)
    _ (refcellNew ty.size).closed (fun k x => refcellNewBody ty.size k.toExpr x.toExpr)
    (new_subst ty.size) (fun E L tid => wp_refcell_new_body E L tid ty)

theorem refcell_into_inner_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal (refcellIntoInner ty.size) (packedUnaryFunction (refcellIntoInnerParams ty wf)).own :=
  owned_unary_type (refcellType ty) ty (refcellWf ty wf) wf
    _ (refcellIntoInner ty.size).closed (fun k x => refcellIntoInnerBody ty.size k.toExpr x.toExpr)
    (inner_subst ty.size) (fun E L tid => wp_refcell_into_inner_body E L tid ty)

theorem wp_refcell_new_call (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox ty tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refcellType ty) tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (refcellNew ty.size).toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  have beta : (▷ WP (refcellNewBody ty.size k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app (refcellNew ty.size).toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] _ (refcellNew ty.size).closed [k, x]
      (new_subst ty.size k x) post
  iintro HLft HE Hpool HL Hx Hret
  iapply beta
  inext
  iapply wp_refcell_new_body E L tid ty k x post $$ HLft HE Hpool HL Hx Hret

theorem wp_refcell_into_inner_call (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (refcellType ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (refcellIntoInner ty.size).toExpr [k.toExpr, x.toExpr]) {{ post }} := by
  have beta : (▷ WP (refcellIntoInnerBody ty.size k.toExpr x.toExpr) {{ post }}) ⊢
      WP (Expr.app (refcellIntoInner ty.size).toExpr [k.toExpr, x.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "return", .named "x"] _ (refcellIntoInner ty.size).closed [k, x]
      (inner_subst ty.size k x) post
  iintro HLft HE Hpool HL Hx Hret
  iapply beta
  inext
  iapply wp_refcell_into_inner_body E L tid ty k x post $$ HLft HE Hpool HL Hx Hret

theorem wp_refcell_roundtrip (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : PackedType GF) (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (refcellRoundtrip ty.size k x) {{ post }} := by
  let next := refcellRoundtripCont ty.size k
  let body := Expr.app (refcellIntoInner ty.size).toExpr [k.toExpr, .var "cell"]
  iintro #HLft #HE Hpool HL Hx Hret
  iunfold refcellRoundtrip
  iapply wp_refcell_new_call E L tid ty next x post $$ HLft HE Hpool HL Hx [Hret]
  iintro %r Hpool HL Hr
  have subst : body.substValues [.anon, .named "cell"] [next, r] =
      some (.app (refcellIntoInner ty.size).toExpr [k.toExpr, r.toExpr]) := by
    simp [body, Expr.substValues, Expr.substList]
  have beta : (▷ WP (Expr.app (refcellIntoInner ty.size).toExpr [k.toExpr, r.toExpr]) {{ post }}) ⊢
      WP (Expr.app next.toExpr [r.toExpr]) {{ post }} :=
    wp_rec_values .anon [.named "cell"] body next.closed [r] subst post
  iapply beta
  inext
  iapply wp_refcell_into_inner_call E L tid ty k r post $$ HLft HE Hpool HL Hr Hret

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
