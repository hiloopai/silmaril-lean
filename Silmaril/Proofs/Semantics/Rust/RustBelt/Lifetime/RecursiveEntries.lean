module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Entries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Reborrow

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode
open LawfulPartialMap BigSepM

variable {GF : BundledGFunctors}
  [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

theorem recursive_entry_alive_unfold (γa γ : GName) (κ : Lft) (n : IntersectionNames) :
    recursive_entry_alive (GF := GF) γa γ κ n =
      recursive_entry_alive_body γa γ κ (fun k _ => recursive_entry_alive γa γ k) n := by
  unfold recursive_entry_alive
  rw [WellFounded.fix_eq]

theorem recursive_entry_alive_init (γa γ : GName) (κ : Lft) (E : CoPset) :
    ⊢ |={E}=> ∃ n, recursive_entry_alive (GF := GF) γa γ κ n := by
  imod lifetime_entry_init γa γ κ E with ⟨%n, Hentry⟩
  iunfold entry_alive at Hentry
  icases Hentry with ⟨%Pb, %Pi, %count, Hbor, Hcount, Hshift, Hinh⟩
  imodintro
  iexists n
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body recursive_death_shift
  iexists (∅ : BorrowMap), Pb, Pi, count
  iframe Hbor Hcount Hinh
  iintro %I HI Hlive HB HPb Hd
  imod Hshift $$ HB HPb Hd with ⟨HB, HPi, Hfrag⟩
  imodintro
  iframe HI Hlive HB HPi Hfrag

theorem strict_subintersections_lookup (I : IntersectionMap) (κ k : Lft) (m : IntersectionNames) :
    get? (strict_subintersections I κ) k = some m ↔ lft_strict k κ ∧ get? I k = some m := by
  classical
  by_cases h : lft_strict k κ <;> cases hget : get? I k <;>
    simp [strict_subintersections, get?_filter, h, hget]

theorem smaller_live_entries_filter (γa γ : GName) (κ : Lft) (I : IntersectionMap) :
    smaller_live_entries (GF := GF) κ (fun k _ => recursive_entry_alive γa γ k) I ⊣⊢
      intersection_entries (recursive_entry_alive γa γ) (strict_subintersections I κ) := by
  classical
  unfold smaller_live_entries intersection_entries strict_subintersections
  rw [bigSepM_filter]
  apply BiEntails.of_eq
  apply bigSepM_eq_of_forall_eq
  intro k m
  apply BiEntails.to_eq
  constructor
  · iintro Hlive %h
    iapply Hlive
    exact of_decide_eq_true h
  · iintro Hlive %h
    iapply Hlive
    ipureintro
    exact decide_eq_true h

attribute [local instance] intersection_registered_persistent

private theorem restore_smaller (γa γ : GName) (κ target : Lft)
    (I : IntersectionMap) (i : SliceName) (P : IProp GF) (hstrict : lft_strict κ target) :
    ⊢ own_intersections γ I -∗
      smaller_live_entries target (fun k _ => recursive_entry_alive γa γ k) I -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗ ▷ P ={↑borN}=∗
      own_intersections γ I ∗
      smaller_live_entries target (fun k _ => recursive_entry_alive γa γ k) I ∗
      indexed_borrow_own γ κ i 1 .stored ∗ count_ticket γ target 1 := by
  iintro HI Hlive Hi #Hslice HP
  iunfold indexed_borrow_own at Hi
  icases Hi with ⟨%m, #Hm, Hi⟩
  icases intersection_lookup γ I κ m $$ HI Hm with %hfound
  have hlookup := (strict_subintersections_lookup I target κ m).mpr ⟨hstrict, hfound⟩
  icases (smaller_live_entries_filter γa γ target I).1 $$ Hlive with Hlive
  iunfold intersection_entries at Hlive
  icases bigSepM_lookup_acc hlookup $$ Hlive with ⟨Hentry, Hclose⟩
  ieval (rewrite [recursive_entry_alive_unfold]) at Hentry
  iunfold recursive_entry_alive_body at Hentry
  icases Hentry with ⟨%B, %Pb, %Pi, %count, Hbor, Hcount, Hshift, Hinh⟩
  imod indexed_reborrow_restore γa γ κ target m B i Pb P _ LawfulSet.subset_refl $$
    Hm Hbor [Hi] Hslice HP with ⟨Hbor, Hi, Hticket⟩
  · unfold indexed_borrow_own
    iexists m
    iframe Hm Hi
  imodintro
  iframe HI Hi Hticket
  iapply (smaller_live_entries_filter γa γ target I).2
  unfold intersection_entries
  iapply Hclose
  rw [recursive_entry_alive_unfold]
  unfold recursive_entry_alive_body
  iexists (insert B i .stored), Pb, Pi, count
  iframe Hbor Hcount Hshift Hinh

theorem recursive_death_shift_reborrow (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (i : SliceName) (P Pb Pi : IProp GF) (count : Nat) (hstrict : lft_strict κ target) :
    ⊢ intersection_registered γ target n -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗
      recursive_death_shift γa γ target n (fun k _ => recursive_entry_alive γa γ k)
        iprop(indexed_borrow_own γ κ i 1 .stored ∗ Pb) Pi count -∗
      recursive_death_shift γa γ target n (fun k _ => recursive_entry_alive γa γ k)
        iprop(P ∗ Pb) Pi (count + 1) := by
  unfold recursive_death_shift
  iintro #Hn Hi #Hslice Hshift %I HI Hlive HB HPb Hd
  icases later_sep.1 $$ HPb with ⟨HP, HPb⟩
  imod restore_smaller γa γ κ target I i P hstrict $$ HI Hlive Hi Hslice HP with
    ⟨HI, Hlive, Hi, Hticket⟩
  imod Hshift $$ %I HI Hlive HB [Hi HPb] Hd with ⟨HI, Hlive, HB, HPi, Hfrag⟩
  · inext
    iframe Hi HPb
  iunfold count_ticket at Hticket
  icases Hticket with ⟨%m, #Hm, Hticket⟩
  icases intersection_registered_agree γ target n m $$ Hn Hm with %heq
  subst m
  imodintro
  iframe HI Hlive HB HPi
  rw [show (◯ (count + 1) : Auth Nat) = ORA.op (◯ count) (◯ 1) from frag_op]
  iapply iOwn_op
  iframe Hfrag Hticket

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
