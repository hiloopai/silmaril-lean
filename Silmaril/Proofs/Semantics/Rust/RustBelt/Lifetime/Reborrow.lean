module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Entries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
open LawfulPartialMap BigSepM

variable {GF : BundledGFunctors}
  [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]

local bi (IProp GF)

attribute [local instance] intersection_registered_persistent

private theorem borrow_ghost_state_valid (s : BorrowState) :
    ✓ borrow_ghost_state 1 s :=
  ⟨Qp.valid_one, Agree.toAgree_valid⟩

private theorem borrow_ghost_state_injective (q : Qp) :
    Function.Injective (borrow_ghost_state q) := fun _ _ h =>
  DiscreteO.eqv_inj (toAgree.inj (OFE.Dist.of_eq (n := 0) (congrArg Prod.snd h)))

private theorem borrow_state_update (γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (s t : BorrowState) :
    ⊢ intersection_registered (GF := GF) γ κ n -∗ own_borrow n (● to_borrow_map B) -∗
      indexed_borrow_own γ κ i 1 s ==∗
      ⌜get? B i = some s⌝ ∗ own_borrow n (● to_borrow_map (insert B i t)) ∗
      indexed_borrow_own γ κ i 1 t := by
  unfold indexed_borrow_own
  iintro #Hn HB ⟨%m, #Hm, Hi⟩
  icases intersection_registered_agree γ κ n m $$ Hn Hm with %heq
  subst m
  icases iOwn_cmraValid_op $$ [$HB $Hi] with %hv
  obtain ⟨hinc, hvalid⟩ := auth_both_valid_discrete.mp hv
  have hex : Exclusive (borrow_ghost_state 1 s) := by
    unfold borrow_ghost_state
    infer_instance
  have hslot := (Heap.exclusive_singleton_inc_iff hex hvalid).mp hinc
  have hs : get? B i = some s := by
    obtain ⟨state, found, heq⟩ := Option.map_eq_some_iff.mp
      (show (get? B i).map (borrow_ghost_state 1) = some (borrow_ghost_state 1 s) by
        simpa only [to_borrow_map, get?_map] using hslot)
    rwa [borrow_ghost_state_injective 1 heq] at found
  have hupdate : ORA.op (● to_borrow_map B)
      (◯ (PartialMap.singleton i (borrow_ghost_state 1 s) : BorrowGhostMap)) ~~>
      ORA.op (● to_borrow_map (insert B i t))
      (◯ (PartialMap.singleton i (borrow_ghost_state 1 t) : BorrowGhostMap)) := by
    simp only [to_borrow_map, map_insert]
    exact auth_update (Heap.singleton_local_update hslot
      (LocalUpdate.exclusive (borrow_ghost_state_valid t)))
  imod iOwn_update_op (F := constOF (Auth BorrowGhostMap)) hupdate $$ [$HB $Hi] with Hboth
  icases iOwn_op $$ Hboth with ⟨HB, Hi⟩
  imodintro
  iframe HB %hs
  iexists n
  iframe Hn Hi

variable [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth Nat))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

theorem indexed_borrow_insert (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (Pb P : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ entry_borrow_alive γa γ κ n B Pb -∗ ▷ P ={E}=∗
      ∃ i, ⌜get? B i = none⌝ ∗ slice borN i P ∗ indexed_borrow_own γ κ i 1 .stored ∗
        entry_borrow_alive γa γ κ n (insert B i .stored) iprop(P ∗ Pb) := by
  unfold entry_borrow_alive
  iintro #Hn ⟨HB, Hbox, Haccount⟩ HP
  imod slice_insert_full (q := false) hE $$ [$HP $Hbox] with ⟨%i, %hflag, #Hslice, Hbox⟩
  ieval (dsimp [BIBase.laterN, Bool.toNat, Nat.repeat]) at Hbox
  have hB : get? B i = none := by
    rw [get?_map, Option.map_eq_none_iff] at hflag
    exact hflag
  have hghost : get? (to_borrow_map B) i = none := by
    rw [to_borrow_map, get?_map, hB]
    rfl
  have hupdate := auth_update_alloc (Heap.alloc_singleton_local_update hghost
    (borrow_ghost_state_valid .stored))
  imod iOwn_update hupdate $$ HB with ⟨HB, Hi⟩
  imodintro
  iexists i
  simp only [map_insert, to_borrow_map, borrow_filled, (bigSepM_insert hB).to_eq,
    borrow_accounting]
  iframe Hslice Hbox Haccount HB %hB
  unfold indexed_borrow_own
  iexists n
  iframe Hn Hi

theorem indexed_reborrow_open (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (Pb P : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E)
    (hstrict : lft_strict κ target) :
    ⊢ intersection_registered γ κ n -∗ entry_borrow_alive γa γ κ n B Pb -∗
      indexed_borrow_own γ κ i 1 .stored -∗ slice borN i P -∗ count_ticket γ target 1 ={E}=∗
      entry_borrow_alive γa γ κ n (insert B i (.reborrowed target)) Pb ∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) ∗ ▷ P := by
  unfold entry_borrow_alive
  iintro #Hn ⟨HB, Hbox, Haccount⟩ Hi #Hslice Hticket
  imod borrow_state_update γ κ n B i .stored (.reborrowed target) $$ Hn HB Hi with ⟨%hs, HB, Hi⟩
  have hflag : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some true := by
    rw [get?_map, hs]
    rfl
  imod slice_empty (q := false) hE hflag $$ [$Hslice $Hbox] with ⟨HP, Hbox⟩
  ieval (dsimp [BIBase.laterN, Bool.toNat, Nat.repeat]) at Hbox
  icases (bigSepM_delete hs).1 $$ Haccount with ⟨_, Haccount⟩
  imodintro
  simp only [map_insert, borrow_filled, bigSepM_insert_delete.to_eq, borrow_accounting]
  iframe HB Hbox Haccount Hi HP Hticket %hstrict

theorem indexed_reborrow_restore (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (Pb P : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ entry_borrow_alive γa γ κ n B Pb -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗ ▷ P ={E}=∗
      entry_borrow_alive γa γ κ n (insert B i .stored) Pb ∗
      indexed_borrow_own γ κ i 1 .stored ∗ count_ticket γ target 1 := by
  unfold entry_borrow_alive
  iintro #Hn ⟨HB, Hbox, Haccount⟩ Hi #Hslice HP
  imod borrow_state_update γ κ n B i (.reborrowed target) .stored $$ Hn HB Hi with ⟨%hs, HB, Hi⟩
  have hflag : get? (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) i = some false := by
    rw [get?_map, hs]
    rfl
  imod slice_fill (q := false) hE hflag $$ [$Hslice $HP $Hbox] with Hbox
  ieval (dsimp [BIBase.laterN, Bool.toNat, Nat.repeat]) at Hbox
  icases (bigSepM_delete hs).1 $$ Haccount with ⟨Hticket, Haccount⟩
  iunfold borrow_accounting at Hticket
  icases Hticket with ⟨_, Hticket⟩
  imodintro
  simp only [map_insert, borrow_filled, bigSepM_insert_delete.to_eq, borrow_accounting]
  iframe HB Hbox Haccount Hi Hticket

variable [ElemG GF (constOF (Auth InheritanceGhost))]

theorem indexed_reborrow_restore_registered (γa γ : GName) (κ target : Lft)
    (I K : IntersectionMap) (i : SliceName) (P : IProp GF)
    (hstrict : lft_strict κ target)
    (covered : ∀ k n, lft_strict k target → get? I k = some n → get? K k = some n) :
    ⊢ own_intersections γ I -∗ alive_intersection_entries γa γ K -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗ ▷ P ={↑borN}=∗
      own_intersections γ I ∗ alive_intersection_entries γa γ K ∗
      indexed_borrow_own γ κ i 1 .stored ∗ count_ticket γ target 1 := by
  iintro HI HK Hi #Hslice HP
  iunfold indexed_borrow_own at Hi
  icases Hi with ⟨%n, #Hn, Hi⟩
  icases intersection_lookup γ I κ n $$ HI Hn with %found
  unfold alive_intersection_entries intersection_entries
  icases bigSepM_lookup_acc (covered κ n hstrict found) $$ HK with ⟨⟨%B, Hentry⟩, Hclose⟩
  iunfold entry_alive at Hentry
  icases Hentry with ⟨%Pb, %Pi, %count, Hbor, Hcount, Hshift, Hinh⟩
  imod indexed_reborrow_restore γa γ κ target n B i Pb P _ (fun _ h => h) $$
    Hn Hbor [Hi] Hslice HP with ⟨Hbor, Hi, Hticket⟩
  · unfold indexed_borrow_own
    iexists n
    iframe Hn Hi
  imodintro
  iframe HI Hi Hticket
  iapply Hclose
  iexists (insert B i .stored)
  unfold entry_alive
  iexists Pb, Pi, count
  iframe Hbor Hcount Hshift Hinh

theorem lifetime_entry_kill_reborrow (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (B : BorrowMap) (I deadKeys liveKeys : IntersectionMap) (i : SliceName)
    (P Pb Pi : IProp GF) (count : Nat) (hstrict : lft_strict κ target)
    (largerDead : ∀ k m, lft_strict target k → get? I k = some m → get? deadKeys k = some m)
    (smallerLive : ∀ k m, lft_strict k target → get? I k = some m → get? liveKeys k = some m) :
    ⊢ intersection_registered γ target n -∗ own_intersections γ I -∗
      intersection_entries (fun _ m => own_count m (● 0)) deadKeys -∗
      alive_intersection_entries γa γ liveKeys -∗
      entry_borrow_alive γa γ target n B iprop(P ∗ Pb) -∗ own_count n (● (count + 1)) -∗
      entry_inheritance n false Pi -∗
      entry_death_shift γa γ target n I liveKeys iprop(indexed_borrow_own γ κ i 1 .stored ∗ Pb)
        Pi count -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗ lft_dead γa target
        ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ m => own_count m (● 0)) deadKeys ∗
      alive_intersection_entries γa γ liveKeys ∗ entry_dead n := by
  iintro #Hn HI Hzeros Hlive Hborrow Hcount Hinh Hshift Hi #Hslice Hdead
  iapply lifetime_entry_kill_with γa γ target n B I deadKeys _ LawfulSet.union_subset_left
    LawfulSet.union_subset_right (alive_intersection_entries γa γ liveKeys) _ Pi (count + 1)
    largerDead $$ HI Hzeros Hlive Hborrow Hcount Hinh [Hshift Hi] Hdead
  iintro HI Hlive HB HPb Hdead
  icases later_sep.1 $$ HPb with ⟨HP, HPb⟩
  imod indexed_reborrow_restore_registered γa γ κ target I liveKeys i P hstrict smallerLive $$
    HI Hlive Hi Hslice HP with ⟨HI, Hlive, Hi, Hticket⟩
  iunfold entry_death_shift at Hshift
  imod Hshift $$ HI Hlive HB [Hi HPb] Hdead with ⟨HI, Hlive, HB, HPi, Hfrag⟩
  · inext
    iframe Hi HPb
  iunfold count_ticket at Hticket
  icases Hticket with ⟨%m, #Hm, Hticket⟩
  icases intersection_registered_agree γ target n m $$ Hn Hm with %heq
  subst m
  imodintro
  iframe HI Hlive HB HPi
  have hsum : (◯ (count + 1) : Auth Nat) = ORA.op (◯ count) (◯ 1) := frag_op
  rw [hsum]
  iapply iOwn_op
  iframe Hfrag Hticket

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
