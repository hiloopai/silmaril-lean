module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
open LawfulPartialMap BigSepM
open scoped Iris.Algebra.TimeReceipt

theorem intersection_kill_set_upward (I : IntersectionMap) (a : AtomicLft)
    {κ κ' : Lft} {n n' : IntersectionNames}
    (selected : get? (intersection_kill_set I a) κ = some n)
    (larger : κ ⊆ κ') (found : get? I κ' = some n') :
    get? (intersection_kill_set I a) κ' = some n' := by
  have hmem := (intersection_kill_set_lookup I a κ n).mp selected |>.1
  apply (intersection_kill_set_lookup I a κ' n').mpr
  refine ⟨mem_iff_multiplicity_pos.mpr (?_), found⟩
  exact Nat.lt_of_lt_of_le (mem_iff_multiplicity_pos.mp hmem) (Iris.Std.subset_iff.mp larger a)

variable {GF : BundledGFunctors}

local bi (IProp GF)

section Count

variable [ElemG GF (constOF (Auth Nat))]

section Ticket

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]

theorem count_ticket_bound (γ : GName) (κ : Lft) (n : IntersectionNames) (count tickets : Nat) :
    ⊢ intersection_registered (GF := GF) γ κ n -∗ own_count n (● count) -∗
      count_ticket γ κ tickets -∗ ⌜tickets ≤ count⌝ := by
  iintro Hname Hauth Hticket
  iunfold count_ticket at Hticket
  icases Hticket with ⟨%m, Hm, Hfrag⟩
  icases intersection_registered_agree γ κ n m $$ Hname Hm with %heq
  subst m
  icases iOwn_cmraValid_op $$ [$Hauth $Hfrag] with %h
  obtain ⟨rest, hrest⟩ := CommMonoidLike.included_iff.mp (auth_both_valid_discrete.mp h).1
  ipureintro
  omega

attribute [local instance] intersection_registered_persistent

theorem count_ticket_issue (γ : GName) (κ : Lft) (n : IntersectionNames) (count : Nat) :
    ⊢ intersection_registered (GF := GF) γ κ n -∗ own_count n (● count) ==∗
      own_count n (● (count + 1)) ∗ count_ticket γ κ 1 := by
  iintro #Hname Hcount
  have update : (● count : Auth Nat) ~~> ORA.op (Auth.auth (.own 1) (count + 1)) (Auth.frag (1 : Nat)) := by
    apply auth_update_alloc
    apply discrete_unital_triv_local_update (fun _ => trivial)
    intro rest hrest
    change count = 0 + rest at hrest
    change count + 1 = 1 + rest
    omega
  imod iOwn_update update $$ Hcount with Hboth
  icases iOwn_op $$ Hboth with ⟨Hcount, Hticket⟩
  imodintro
  iframe Hcount
  unfold count_ticket
  iexists n
  iframe Hname Hticket

end Ticket

private theorem reset_count (n : IntersectionNames) (count : Nat) :
    ⊢ own_count (GF := GF) n (● count) -∗ own_count n (◯ count) ==∗ own_count n (● 0) := by
  iintro Hauth Hfrag
  iapply iOwn_update _ $$ [Hauth Hfrag]
  · apply auth_update_dealloc
    apply discrete_unital_triv_local_update (fun _ => trivial)
    intro rest hrest
    change count = count + rest at hrest
    change 0 = 0 + rest
    omega
  · iapply iOwn_op
    iframe Hauth Hfrag

end Count

section Inheritance

variable [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF]
  {hlc : HasLC} [InvGS_gen hlc GF]

theorem entry_inheritance_fill (n : IntersectionNames) (P : IProp GF) (E : CoPset)
    (hE : ↑inhN ⊆ E) :
    ⊢ entry_inheritance n false P -∗ ▷ P ={E}=∗ entry_inheritance n true P := by
  have hflags (S : InheritanceSet) :
      Iris.Std.PartialMap.map (M := SliceMap) (fun _ => true) (inheritance_flags S false) = inheritance_flags S true := by
    apply _root_.Std.ExtTreeMap.ext_getElem?
    intro i
    change get? (M := SliceMap) _ i = get? (M := SliceMap) _ i
    simp only [inheritance_flags, get?_map, Option.map_map, Function.comp_def]
  unfold entry_inheritance
  iintro ⟨%S, Hauth, Hbox⟩ HP
  imod box_fill E hE $$ [$Hbox $HP] with Hbox
  imodintro
  iexists S
  rw [← hflags S]
  iframe Hauth Hbox

end Inheritance

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]


attribute [local instance] lft_dead_persistent intersection_registered_persistent

theorem lifetime_registry_init (γa : GName) (E : CoPset) :
    ⊢ |={E}=> ∃ γ, intersection_ctx γ (lifetime_entry (GF := GF) γa γ) :=
  intersection_ctx_init_named E (lifetime_entry γa)

theorem lifetime_entry_init (γa γ : GName) (κ : Lft) (E : CoPset) :
    ⊢ |={E}=> ∃ n, entry_alive (GF := GF) γa γ κ n ∅ := by
  imod iOwn_alloc (F := constOF (Auth BorrowGhostMap)) (● (∅ : BorrowGhostMap))
    (auth_valid.mpr unit_valid) with ⟨%γb, HB⟩
  imod iOwn_alloc (F := constOF (Auth Nat)) ((● (0 : Nat)) • (◯ (0 : Nat)))
    (auth_both_valid_2 unit_valid (inc_refl _)) with ⟨%γc, HC⟩
  imod iOwn_alloc (F := constOF (Auth InheritanceGhost))
    (● DisjointLeibnizSet.valid (∅ : InheritanceSet))
    (auth_valid.mpr DisjointLeibnizSet.valid_set) with ⟨%γi, HI⟩
  icases iOwn_op $$ HC with ⟨HC, HCfrag⟩
  imodintro
  iexists (⟨γb, γc, γi⟩ : IntersectionNames)
  unfold entry_alive
  iexists iprop(emp), iprop(emp), 0
  iframe HC
  isplitl [HB]
  · unfold entry_borrow_alive
    simp only [to_borrow_map, map_empty, bigSepM_empty.to_eq]
    iframe HB
    rw [sep_emp.to_eq]
    iapply box_alloc (GF := GF) (M := SliceMap) borN
  isplitl [HCfrag]
  · iintro Hdead HP _
    imodintro
    iframe Hdead HP HCfrag
  · unfold entry_inheritance
    iexists (∅ : InheritanceSet)
    iframe HI
    exact box_alloc inhN

theorem lifetime_entry_register (γa γ : GName) (E : CoPset) (κ : Lft)
    (hE : ↑intersectionN ⊆ E) :
    ⊢ intersection_ctx γ (lifetime_entry (GF := GF) γa γ) ={E}=∗
      ∃ n, intersection_registered γ κ n := by
  iintro Hctx
  iapply intersection_register γ (lifetime_entry γa γ) E κ hE $$ Hctx []
  imod lifetime_entry_init γa γ κ (E \ ↑intersectionN) with ⟨%n, Hentry⟩
  imodintro
  iexists n
  inext
  unfold lifetime_entry
  ileft
  iexists (∅ : BorrowMap)
  iexact Hentry

theorem lifetime_entry_kill_with (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (I K : IntersectionMap) (E : CoPset) (hbor : ↑borN ⊆ E) (hinh : ↑inhN ⊆ E)
    (F Pb Pi : IProp GF) (count : Nat)
    (covered : ∀ κ' m, lft_strict κ κ' → get? I κ' = some m → get? K κ' = some m) :
    ⊢ own_intersections γ I -∗ intersection_entries (fun _ m => own_count m (● 0)) K -∗
      F -∗ entry_borrow_alive γa γ κ n B Pb -∗ own_count n (● count) -∗
      entry_inheritance n false Pi -∗
      (own_intersections γ I -∗ F -∗ entry_borrow_dead n -∗ ▷ Pb -∗ lft_dead γa κ ={↑borN}=∗
        own_intersections γ I ∗ F ∗ entry_borrow_dead n ∗ ▷ Pi ∗ own_count n (◯ count)) -∗
      lft_dead γa κ ={E}=∗
      own_intersections γ I ∗ intersection_entries (fun _ m => own_count m (● 0)) K ∗ F ∗ entry_dead n := by
  iintro HI Hzeros HF Hborrow Hcount Hinh Hshift #Hdead
  iunfold entry_borrow_alive at Hborrow
  icases Hborrow with ⟨HB, Hbox, Haccount⟩
  ihave ⟨%stored, HI, Hzeros⟩ :
      (⌜∀ i s, get? B i = some s → s = .stored⌝ ∗ own_intersections γ I ∗
        intersection_entries (fun _ m => own_count m (● 0)) K) $$ [HI Hzeros Haccount]
  · iapply persistent_and_sep_mp
    isplit
    · iintro %i %s %hs
      cases s with
      | stored => itrivial
      | opened q =>
        icases bigSepM_lookup hs $$ Haccount with Htok
        iunfold borrow_accounting at Htok
        iapply false_elim
        iapply lft_tok_dead γa q κ $$ Htok Hdead
      | reborrowed target =>
        icases bigSepM_lookup hs $$ Haccount with Htarget
        iunfold borrow_accounting at Htarget
        icases Htarget with ⟨%hstrict, Hticket⟩
        iunfold count_ticket at Hticket
        icases Hticket with ⟨%m, #Hname, Hfrag⟩
        icases intersection_lookup γ I target m $$ HI Hname with %found
        iunfold intersection_entries at Hzeros
        icases bigSepM_lookup (covered target m hstrict found) $$ Hzeros with Hzero
        icases iOwn_cmraValid_op $$ [$Hzero $Hfrag] with %h
        obtain ⟨rest, hrest⟩ := CommMonoidLike.included_iff.mp (auth_both_valid_discrete.mp h).1
        ipureintro
        omega
    · iframe HI Hzeros
  have hfilled : PartialMap.all (fun _ b => b = true) (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) :=
    fun i b hb => by
      rw [get?_map] at hb
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [stored i s hs]
      rfl
  imod box_empty E hbor hfilled $$ Hbox with ⟨HPb, Hbox⟩
  ihave HBdead : entry_borrow_dead n $$ [HB Hbox]
  · unfold entry_borrow_dead
    iexists B, Pb
    have flags :
        Iris.Std.PartialMap.map (M := SliceMap) (fun _ => false)
          (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) =
        Iris.Std.PartialMap.map (M := SliceMap) (fun _ => false) B := by
      apply _root_.Std.ExtTreeMap.ext_getElem?
      intro i
      change get? (M := SliceMap) _ i = get? (M := SliceMap) _ i
      simp only [get?_map, Option.map_map, Function.comp_def]
    rw [← flags]
    iframe HB Hbox %stored
  imod fupd_mask_mono hbor $$ (Hshift $$ HI HF HBdead HPb Hdead) with
    ⟨HI, HF, HBdead, HPi, Htickets⟩
  imod reset_count n count $$ Hcount Htickets with Hzero
  imod entry_inheritance_fill n Pi E hinh $$ Hinh HPi with Hinh
  imodintro
  iframe HI Hzeros HF
  unfold entry_dead
  iexists Pi
  iframe HBdead Hzero Hinh

theorem lifetime_entry_kill (γa γ : GName) (κ : Lft) (n : IntersectionNames) (B : BorrowMap)
    (I K : IntersectionMap) (E : CoPset) (hbor : ↑borN ⊆ E) (hinh : ↑inhN ⊆ E)
    (covered : ∀ κ' m, lft_strict κ κ' → get? I κ' = some m → get? K κ' = some m) :
    ⊢ own_intersections γ I -∗ intersection_entries (fun _ m => own_count m (● 0)) K -∗
      entry_alive (GF := GF) γa γ κ n B -∗ lft_dead γa κ ={E}=∗
      own_intersections γ I ∗ intersection_entries (fun _ m => own_count m (● 0)) K ∗ entry_dead n := by
  unfold entry_alive
  iintro HI Hzeros ⟨%Pb, %Pi, %count, Hborrow, Hcount, Hshift, Hinh⟩ Hdead
  imod lifetime_entry_kill_with γa γ κ n B I K E hbor hinh iprop(emp) Pb Pi count covered $$
    HI Hzeros [] Hborrow Hcount Hinh [Hshift] Hdead with ⟨HI, Hzeros, _, Hentry⟩
  · iempintro
  · iintro HI _ HB HPb Hdead
    imod Hshift $$ HB HPb Hdead with ⟨HB, HPi, Hcount⟩
    imodintro
    iframe HI HB HPi Hcount
  imodintro
  iframe HI Hzeros Hentry

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
