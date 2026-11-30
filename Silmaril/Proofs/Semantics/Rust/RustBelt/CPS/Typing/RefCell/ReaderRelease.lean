module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Drop.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderState
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed
open Iris Iris.BI Iris.OFE Iris.ORA Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

omit [ElemG GF (constOF RefCellGhost)] in
theorem reading_branch (tid : NaInvPoolName) (l : Location) (β ν : Lft)
    (ty : PackedType GF) (q : Qp) (n : ReaderCount) :
    refcellBranch tid l β ty (readingState ν q n) ⊣⊢
      iprop(refcellRestore β ν tid l ty ∗ ty.shared (lft_intersect β ν) tid (l.shift 1) ∗
        (∃ p : Qp, ⌜q + p = 1⌝ ∗ lft_tok G.atomicName p ν)) := by
  constructor
  · iunfold refcellBranch, readingState
    iintro ⟨%ν', %eq, Hrestore, Hshr, Hrest⟩
    have same : ν = ν' :=
      DiscreteO.eqv_inj (toAgree.inj (OFE.Dist.of_eq (n := 0) eq))
    subst ν'
    iframe Hrestore Hshr Hrest
  · iunfold refcellBranch, readingState
    iintro ⟨Hrestore, Hshr, Hrest⟩
    iexists ν
    isplitl []
    · ipureintro
      rfl
    isplitl [Hrestore]
    · iexact Hrestore
    isplitl [Hshr]
    · iexact Hshr
    iexact Hrest

theorem refcell_reader_release_more_step (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (q r : Qp) (n : ReaderCount) :
    ⊢ mapsto l 1 (.lit (.int (stateCount (readingState ν (q + r) (oneReader + n)) - 1))) -∗
      countAuthority γ (readingState ν (q + r) (oneReader + n)) -∗
      refcellBranch tid l β ty (readingState ν (q + r) (oneReader + n)) -∗
      lft_tok G.atomicName q ν -∗ readerFragment γ ν q oneReader
      ={↑lftN}[∅]▷=∗
        mapsto l 1 (.lit (.int (stateCount (readingState ν r n)))) ∗
        countAuthority γ (readingState ν r n) ∗ refcellBranch tid l β ty (readingState ν r n) := by
  iintro Hcount Hauth Hstate Hν Hfrag
  icases (reading_branch tid l β ν ty (q + r) (oneReader + n)).mp $$ Hstate with
    ⟨Hrestore, Hshr, %p, %full, Hrest⟩
  imod count_reader_release_more γ ν q r n $$ Hauth Hfrag with Hauth
  iapply step_fupd_intro LawfulSet.empty_subset
  inext
  have count : stateCount (readingState ν (q + r) (oneReader + n)) - 1 =
      stateCount (readingState ν r n) := by
    change (↑(1 + n.car.val) : Int) - 1 = (n.car.val : Int)
    omega
  isimp only [count] at Hcount
  iframe Hcount Hauth
  iapply (reading_branch tid l β ν ty r n).mpr
  iframe Hrestore Hshr
  iexists (q + p)
  ihave Hrest := ((lft_tok_fractional (GF := GF) G.atomicName ν).fractional q p).mpr $$
    [$Hν $Hrest]
  iframe Hrest
  ipureintro
  have eq : r + (q + p) = (q + r) + p := by
    apply Subtype.ext
    change r.val + (q.val + p.val) = (q.val + r.val) + p.val
    rw [← Rat.add_assoc, Rat.add_comm r.val q.val]
  exact eq.trans full

theorem refcell_reader_release_last_idle (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (q : Qp) :
    ⊢ mapsto l 1 (.lit (.int 0)) -∗ countAuthority γ (readingState ν q oneReader) -∗
      refcellBranch tid l β ty (readingState ν q oneReader) -∗
      lft_tok G.atomicName q ν -∗ readerFragment γ ν q oneReader
      ={↑lftN}[∅]▷=∗ refcellIdle tid l γ β ty := by
  iintro Hcount Hauth Hstate Hν Hfrag
  icases (reading_branch tid l β ν ty q oneReader).mp $$ Hstate with
    ⟨Hrestore, _, %p, %full, Hrest⟩
  imod count_reader_release_last γ ν q $$ Hauth Hfrag with Hauth
  have split := (lft_tok_fractional (GF := GF) G.atomicName ν).fractional q p
  rw [full] at split
  ihave Hfull := split.mpr $$ [$Hν $Hrest]
  iunfold refcellRestore at Hrestore
  ihave Hstep := Hrestore $$ Hfull
  iapply step_fupd_wand $$ Hstep [Hcount Hauth]
  iintro Hpayload
  iunfold refcellIdle
  iframe Hcount Hauth Hpayload

theorem refcell_reader_release_step (tid : NaInvPoolName) (l : Location) (γ : GName) (β ν : Lft)
    (ty : PackedType GF) (s : RefCellState) (q : Qp) :
    ⊢ mapsto l 1 (.lit (.int (stateCount s - 1))) -∗ countAuthority γ s -∗
      refcellBranch tid l β ty s -∗ lft_tok G.atomicName q ν -∗ readerFragment γ ν q oneReader
      ={↑lftN}[∅]▷=∗ refcellInvariant tid l γ β ty := by
  iintro Hcount Hauth Hstate Hν Hfrag
  have inspect : countAuthority (GF := GF) γ s ∗ readerFragment γ ν q oneReader ⊢
      ⌜s = readingState ν q oneReader ∨ ∃ r n, s = readingState ν (q + r) (oneReader + n)⌝ :=
    by
      iintro ⟨Hauth, Hfrag⟩
      iapply reader_matches_authority γ s ν q $$ Hauth Hfrag
  have keep := (and_intro inspect .rfl).trans persistent_and_sep_mp
  icases keep $$ [$Hauth $Hfrag] with ⟨%hmatch, Hauth, Hfrag⟩
  rcases hmatch with last | ⟨r, n, more⟩
  · subst s
    isimp only [show stateCount (readingState ν q oneReader) - 1 = 0 from rfl] at Hcount
    ihave Hstep := refcell_reader_release_last_idle tid l γ β ν ty q $$ Hcount Hauth Hstate Hν Hfrag
    iapply step_fupd_wand $$ Hstep []
    iintro Hidle
    iunfold refcellInvariant
    iexists (none : RefCellState)
    isimp only [stateCount, refcellBranch]
    iunfold refcellIdle at Hidle
    iexact Hidle
  · subst s
    ihave Hstep := refcell_reader_release_more_step tid l γ β ν ty q r n $$ Hcount Hauth Hstate Hν Hfrag
    iapply step_fupd_wand $$ Hstep []
    iintro ⟨Hcount, Hauth, Hbranch⟩
    iunfold refcellInvariant
    iexists (readingState ν r n)
    iframe Hcount Hauth Hbranch

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_reader_integer_op (op : BinOp) (x y z : Int)
    (eval : ∀ heap, BinOpEval heap op (.int x) (.int y) (.int z))
    (det : ∀ heap v, BinOpEval heap op (.int x) (.int y) v → v = .int z)
    (post : Value → IProp GF) :
    (▷ post (.lit (.int z))) ⊢
      WP (Expr.binOp op (.lit (.int x)) (.lit (.int y))) {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  let result := Expr.lit (.int z)
  have base (heap : Heap) : BaseStep.Reducible
      (Expr.binOp op (.lit (.int x)) (.lit (.int y)), heap) :=
    ⟨[], result, heap, [], rfl, .binOp (eval heap)⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := ⊤) (s := .NotStuck) ⊤
    (e₂ := result) (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iapply wp_value (show Language.IntoVal result (.lit (.int z)) from ⟨rfl⟩)
    iexact H
  · intro heap obs next final children step
    obtain ⟨empty, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) step
    cases head with
    | control head => cases head
    | binOp evaluated => exact ⟨empty, rfl, congrArg Expr.lit (det heap _ evaluated), rfl⟩

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_reader_count_store (l : Location) (op : BinOp) (x y z : Int)
    (eval : ∀ heap, BinOpEval heap op (.int x) (.int y) (.int z))
    (det : ∀ heap v, BinOpEval heap op (.int x) (.int y) v → v = .int z) :
    ▷ mapsto (GF := GF) l 1 (.lit (.int x)) ⊢
      WP (Expr.write .na1 (.lit (.loc l)) (.binOp op (.lit (.int x)) (.lit (.int y)))) {{ _w,
        mapsto l 1 (.lit (.int z)) }} := by
  let rhs := Expr.binOp op (.lit (.int x)) (.lit (.int y))
  let addr : Value := .lit (.loc l)
  let post : Value → IProp GF := fun _ => mapsto l 1 (.lit (.int z))
  have bind : WP rhs {{ v, WP (Expr.write .na1 addr.toExpr v.toExpr) {{ post }} }} ⊢
      WP (Expr.write .na1 addr.toExpr rhs) {{ post }} :=
    wp_bind (EvContext.fill ([.writeR .na1 addr] : Context))
  change (▷ mapsto l 1 (.lit (.int x))) ⊢ WP (Expr.write .na1 addr.toExpr rhs) {{ post }}
  iintro Hcount
  iapply bind
  iapply wp_reader_integer_op op x y z eval det
  inext
  isimp only [addr, Value.toExpr]
  ihave Hwrite := wp_write_na (GF := GF) ⊤ l (.lit (.int x))
    (show (Expr.lit (.int z)).toValue = some (.lit (.int z)) from rfl) $$ [Hcount]
  · iapply later_intro $$ Hcount
  iapply wp_wand $$ Hwrite
  iintro %_ ⟨_, Hcount⟩
  iexact Hcount

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_ref_drop_observed_count (l : Location) (z : Int) (P : IProp GF)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ ▷ mapsto l 1 (.lit (.int z)) -∗
      ▷ (mapsto l 1 (.lit (.int (z - 1))) ={↑lftN}[∅]▷=∗ P) -∗
      (P -∗ WP tail {{ post }}) -∗ WP (refDropCountThen (.lit (.loc l)) tail) {{ post }} := by
  let finish := Expr.letIn .anon endLifetimeExpr tail
  let code := refDropAfterCount (.lit (.loc l)) (.var "n") tail
  have finishClosed : finish.Closed [] := by
    simpa [finish, Expr.letIn, endLifetimeExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using closed
  have codeClosed : code.Closed ["n"] := by
    have weaker := closed_weaken _ closed (larger := ["n"]) (by simp)
    simpa [code, refDropAfterCount, Expr.letIn, endLifetimeExpr, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap] using weaker
  iintro Hcount Hstep Hnext
  iunfold refDropCountThen
  iapply wp_spawn_let (.named "n") _ code codeClosed
  ihave Hread := wp_read_na (GF := GF) ⊤ l 1 (.lit (.int z)) $$ Hcount
  iapply wp_wand $$ Hread
  iintro %v ⟨%eq, Hcount⟩
  subst v
  inext
  have reduced : Expr.substBinder (.named "n") (Value.lit (.int z)).toExpr code =
      .letIn .anon (.write .na1 (.lit (.loc l)) (.binOp .minus (.lit (.int z)) (.lit (.int 1)))) finish := by
    have stable := subst_eq_self_of_closed _ "n" (.lit (.int z)) closed (by simp)
    simp [code, finish, refDropAfterCount, Expr.substBinder, Value.toExpr, Expr.letIn,
      Expr.subst, Expr.substEach, stable, endLifetimeExpr, Binder.names, Binder.name?, List.filterMap]
  isimp only [reduced]
  iapply wp_spawn_let .anon _ finish finishClosed
  have minus := wp_reader_count_store (GF := GF) l .minus z 1 (z - 1)
    (fun _ => .minus ..) (fun _ _ h => by cases h; rfl)
  ihave Hwrite := minus $$ [Hcount]
  · iapply later_intro $$ Hcount
  iapply wp_wand $$ Hwrite
  iintro %_ Hcount
  inext
  iunfold Expr.substBinder, finish
  iapply wp_spawn_let .anon _ tail closed
  ihave Hstep := Hstep $$ Hcount
  ihave Hstep := step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top $$ Hstep
  iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := endLifetimeExpr) rfl LawfulSet.empty_subset $$
    Hstep [Hnext]
  iapply wp_end_lifetime
  inext
  iintro Hinv
  imodintro
  inext
  iunfold Expr.substBinder
  iapply Hnext $$ Hinv

/-- The physical decrement from two to one retains the pre-existing reader's
fragment and token and keeps the backing loan available to that reader. -/
theorem wp_ref_drop_two_to_one_open (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (released kept : Qp) :
    ⊢ ▷ mapsto l 1 (.lit (.int 2)) -∗
      ▷ countAuthority γ (readingState ν (released + kept) (oneReader + oneReader)) -∗
      ▷ refcellBranch tid l β ty (readingState ν (released + kept) (oneReader + oneReader)) -∗
      lft_tok G.atomicName released ν -∗ readerFragment γ ν released oneReader -∗
      lft_tok G.atomicName kept ν -∗ readerFragment γ ν kept oneReader -∗
      WP (refDropCountThen (.lit (.loc l)) (.lit (.int 1))) {{ v,
        ⌜v = .lit (.int 1)⌝ ∗ mapsto l 1 (.lit (.int 1)) ∗
          countAuthority γ (readingState ν kept oneReader) ∗
          refcellBranch tid l β ty (readingState ν kept oneReader) ∗
          lft_tok G.atomicName kept ν ∗ readerFragment γ ν kept oneReader }} := by
  let P := iprop(mapsto l 1 (.lit (.int 1)) ∗ countAuthority γ (readingState ν kept oneReader) ∗
    refcellBranch tid l β ty (readingState ν kept oneReader))
  let post : Value → IProp GF := fun v => iprop(⌜v = .lit (.int 1)⌝ ∗
    mapsto l 1 (.lit (.int 1)) ∗ countAuthority γ (readingState ν kept oneReader) ∗
    refcellBranch tid l β ty (readingState ν kept oneReader) ∗
    lft_tok G.atomicName kept ν ∗ readerFragment γ ν kept oneReader)
  iintro Hcount Hauth Hbranch Hreleased Hfrag Hkept HkeptFrag
  iapply wp_ref_drop_observed_count l 2 P (.lit (.int 1)) rfl post $$
    Hcount [Hauth Hbranch Hreleased Hfrag] [Hkept HkeptFrag]
  · inext
    iintro Hcount
    have update := refcell_reader_release_more_step (GF := GF) tid l γ β ν ty released kept oneReader
    simp only [show stateCount (readingState ν (released + kept) (oneReader + oneReader)) - 1 =
      (2 : Int) - 1 from rfl, show stateCount (readingState ν kept oneReader) = 1 from rfl] at update
    iunfold P
    iapply update $$ Hcount Hauth Hbranch Hreleased Hfrag
  · iunfold P
    iintro ⟨Hcount, Hauth, Hbranch⟩
    iapply wp_value (show Language.IntoVal (.lit (.int 1) : Expr) (.lit (.int 1)) from ⟨rfl⟩)
    iunfold post
    iframe Hcount Hauth Hbranch Hkept HkeptFrag
    ipureintro
    rfl

theorem wp_ref_drop_count_open (tid : NaInvPoolName) (l : Location) (γ : GName) (β ν : Lft)
    (ty : PackedType GF) (q : Qp) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ ▷ refcellInvariant tid l γ β ty -∗ lft_tok G.atomicName q ν -∗
      readerFragment γ ν q oneReader -∗
      (refcellInvariant tid l γ β ty -∗ WP tail {{ post }}) -∗
      WP (refDropCountThen (.lit (.loc l)) tail) {{ post }} := by
  iintro Hinv Hν Hfrag Hnext
  iunfold refcellInvariant at Hinv
  icases Hinv with ⟨%s, Hcount, Hauth, Hstate⟩
  -- The count read and decrement supply the steps before the update.
  iapply wp_ref_drop_observed_count l (stateCount s) (refcellInvariant tid l γ β ty)
    tail closed post $$ Hcount [Hauth Hstate Hν Hfrag] Hnext
  inext
  iintro Hcount
  iapply refcell_reader_release_step tid l γ β ν ty s q $$ Hcount Hauth Hstate Hν Hfrag

theorem wp_ref_drop_count (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (value l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗
      refOwnership α ty tid [.lit (.loc value), .lit (.loc l)] -∗
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP tail {{ post }}) -∗
      WP (refDropCountThen (.lit (.loc l)) tail) {{ post }} := by
  iintro #HLft Htok Hpool Hguard Hnext
  iunfold refOwnership at Hguard
  icases Hguard with ⟨%ν, %p, %γ, %β, %original, Hreader, Hν, Hfrag⟩
  iunfold refView at Hreader
  icases Hreader with ⟨_, #Hincl, #Hview⟩
  iapply fupd_wp
  imod lft_incl_acc G.atomicName α β q ⊤ CoPset.subseteq_top $$ Hincl Htok with
    ⟨%r, Htok, Hreturn⟩
  imod na_bor_acc β tid refcellInvN (refcellInvariant tid l γ β original) r ⊤ F
    CoPset.subseteq_top CoPset.subseteq_top hF $$ HLft Hview Htok Hpool with ⟨Hinv, Hpool, Hclose⟩
  imodintro
  iapply wp_ref_drop_count_open tid l γ β ν original p tail closed post $$
    Hinv Hν Hfrag [Hpool Hclose Hreturn Hnext]
  iintro Hinv
  iapply fupd_wp
  imod Hclose $$ [Hinv] Hpool with ⟨Htok, Hpool⟩
  · iapply later_intro $$ Hinv
  imod Hreturn $$ Htok with Htok
  imodintro
  iapply Hnext $$ Htok Hpool

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
