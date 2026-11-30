module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Entries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.OrderedDeath
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Reborrow
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.RecursiveEntries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode

section IntersectionRegistry

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth IntersectionGhostMap))]

local bi (IProp GF)

instance intersection_registered_persistent (γ : GName) (κ : Lft) (n : IntersectionNames) :
    Persistent (intersection_registered (GF := GF) γ κ n) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_registered_persistent γ κ n

/-- Fragments for the same intersection agree on all three names
(`model/primitive.v:62–70`, `96–104`, `130–138`). -/
theorem intersection_registered_agree (γ : GName) (κ : Lft) (n m : IntersectionNames) :
    ⊢ intersection_registered γ κ n -∗ intersection_registered γ κ m -∗ ⌜n = m⌝ :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_registered_agree γ κ n m

/-- A fragment determines the exact authoritative lookup, strengthening the
domain fact in `own_ilft_auth_agree` (`model/primitive.v:35–43`). -/
theorem intersection_lookup (γ : GName) (I : IntersectionMap) (κ : Lft) (n : IntersectionNames) :
    ⊢ own_intersections γ I -∗ intersection_registered γ κ n -∗ ⌜get? I κ = some n⌝ :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_lookup γ I κ n

/-- Insert a fresh key and issue its agreement fragment
(`ilft_create`, `model/faking.v:27–31`). -/
theorem intersection_insert (γ : GName) (I : IntersectionMap) (κ : Lft) (n : IntersectionNames)
    (fresh : get? I κ = none) :
    ⊢ own_intersections γ I ==∗
      own_intersections γ (insert I κ n) ∗ intersection_registered γ κ n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_insert γ I κ n fresh

variable {hlc : HasLC} [InvGS_gen hlc GF]

instance intersection_ctx_persistent (γ : GName) (entry : Lft → IntersectionNames → IProp GF) :
    Persistent (intersection_ctx γ entry) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_ctx_persistent γ entry

/-- Allocate the empty intersection authority from `lft_init`
(`model/primitive.v:21–32`) in its standalone invariant. -/
theorem intersection_ctx_init (E : CoPset) (entry : Lft → IntersectionNames → IProp GF) :
    ⊢ |={E}=> ∃ γ, intersection_ctx γ entry :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_ctx_init E entry

/-- Reuse the names for an existing key or install a new entry, then restore
the caller's mask. The initializer supplies the new names and delayed resource
under the open mask. These abstract the per-entry allocation and initialization
in `ilft_create` (`model/faking.v:18–78`). -/
theorem intersection_register (γ : GName) (entry : Lft → IntersectionNames → IProp GF)
    (E : CoPset) (κ : Lft) (hE : ↑intersectionN ⊆ E) :
    ⊢ intersection_ctx γ entry -∗
      (|={E \ ↑intersectionN}=> ∃ n, ▷ entry κ n) ={E}=∗
      ∃ n, intersection_registered γ κ n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_register γ entry E κ hE

/-- Use a registration to extract the delayed entry. The close wand takes the
entry back and restores the caller's mask (`model/borrow.v:48–61`). -/
theorem intersection_lookup_acc (γ : GName) (entry : Lft → IntersectionNames → IProp GF)
    (E : CoPset) (κ : Lft) (n : IntersectionNames) (hE : ↑intersectionN ⊆ E) :
    ⊢ intersection_ctx γ entry -∗ intersection_registered γ κ n ={E, E \ ↑intersectionN}=∗
      ▷ entry κ n ∗ (▷ entry κ n ={E \ ↑intersectionN, E}=∗ True) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_lookup_acc γ entry E κ n hE

/-- Exactly the registered keys containing the dying atom are selected
(`elem_of_kill_set`, `model/creation.v:103–107`). -/
theorem intersection_kill_set_lookup (I : IntersectionMap) (a : AtomicLft)
    (κ : Lft) (n : IntersectionNames) :
    get? (intersection_kill_set I a) κ = some n ↔ a ∈ κ ∧ get? I κ = some n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_kill_set_lookup I a κ n

open Classical in
/-- Process the finite set selected in `model/creation.v:138–153`. Each selected
key receives a death witness from the dying atom, and other entries stay in `P`.
The boxed premise supplies the transition at each selected key under the same
mask `E`. It must be proved separately for the artifact's borrow and inheritance
state, including the dependencies between intersections in `lft_kill`. -/
theorem intersection_process_affected [ElemG GF (constOF (Auth AtomicMap))]
    (γ γa : GName) (I : IntersectionMap) (a : AtomicLft) (E : CoPset)
    (P Q : Lft → IntersectionNames → IProp GF) :
    ⊢ □ (∀ κ n, ⌜a ∈ κ⌝ → lft_dead γa κ -∗ P κ n ={E}=∗ Q κ n) -∗
      lft_dead γa ({a} : Lft) -∗ own_intersections γ I -∗ intersection_entries P I ={E}=∗
      own_intersections γ I ∗ intersection_entries (fun κ n => if a ∈ κ then Q κ n else P κ n) I :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_process_affected γ γa I a E P Q

end IntersectionRegistry

/-- Insert a full live entry at an unused atomic name and issue its fragment. -/
theorem atomic_alloc_update {A : AtomicMap} {a : AtomicLft} (fresh : get? A a = none) :
    (● A : Auth AtomicMap) ~~>
      (● (insert A a (alive 1))) • (◯ (PartialMap.singleton a (alive 1) : AtomicMap)) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.atomic_alloc_update fresh

/-- Replace the live entry and consume its full fragment in a frame-preserving update. -/
theorem atomic_end_update (A : AtomicMap) (a : AtomicLft) :
    ((● A) • (◯ (PartialMap.singleton a (alive 1) : AtomicMap))) ~~>
      (● (insert A a dead)) • (◯ (PartialMap.singleton a dead : AtomicMap)) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.atomic_end_update A a

section Entry

open scoped Iris.Algebra.TimeReceipt

/-- The affected domain contains every registered supermultiset of a selected
key (`model/creation.v:155–156`). -/
theorem intersection_kill_set_upward (I : IntersectionMap) (a : AtomicLft)
    {κ κ' : Lft} {n n' : IntersectionNames}
    (selected : get? (intersection_kill_set I a) κ = some n)
    (larger : κ ⊆ κ') (found : get? I κ' = some n') :
    get? (intersection_kill_set I a) κ' = some n' :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_kill_set_upward I a selected larger found

variable {GF : BundledGFunctors}

local bi (IProp GF)

section Count

variable [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth Nat))]

/-- Issue one reborrow ticket by incrementing its registered target's
authoritative count (`model/reborrow.v:23–25`). -/
theorem count_ticket_issue (γ : GName) (κ : Lft) (n : IntersectionNames) (count : Nat) :
    ⊢ intersection_registered (GF := GF) γ κ n -∗ own_count n (● count) ==∗
      own_count n (● (count + 1)) ∗ count_ticket γ κ 1 :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.count_ticket_issue γ κ n count

/-- An owned count fragment is bounded by the authority at the registered name.
In particular, a zero count excludes a unit ticket (`model/creation.v:31–36`). -/
theorem count_ticket_bound (γ : GName) (κ : Lft) (n : IntersectionNames) (count tickets : Nat) :
    ⊢ intersection_registered (GF := GF) γ κ n -∗ own_count n (● count) -∗
      count_ticket γ κ tickets -∗ ⌜tickets ≤ count⌝ :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.count_ticket_bound γ κ n count tickets

end Count

section Inheritance

variable [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF]
  {hlc : HasLC} [InvGS_gen hlc GF]

/-- Fill the inheritance slots with the delayed payload under the inheritance
mask, retaining the disjoint authority (`model/primitive.v:473–482`). -/
theorem entry_inheritance_fill (n : IntersectionNames) (P : IProp GF) (E : CoPset)
    (hE : ↑inhN ⊆ E) :
    ⊢ entry_inheritance n false P -∗ ▷ P ={E}=∗ entry_inheritance n true P :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.entry_inheritance_fill n P E hE

end Inheritance

section IndexedBorrow

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

/-- Allocate a full indexed fragment and fill its fresh slice with the delayed
payload (`model/borrow.v:25–47`). -/
theorem indexed_borrow_insert (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (Pb P : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ entry_borrow_alive γa γ κ n B Pb -∗ ▷ P ={E}=∗
      ∃ i, ⌜get? B i = none⌝ ∗ slice borN i P ∗ indexed_borrow_own γ κ i 1 .stored ∗
        entry_borrow_alive γa γ κ n (insert B i .stored) iprop(P ∗ Pb) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.indexed_borrow_insert γa γ κ n B Pb P E hE

/-- Empty the smaller slice and park the larger intersection's unit ticket in
its accounting (`model/reborrow.v:29–53`). -/
theorem indexed_reborrow_open (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (Pb P : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E)
    (hstrict : lft_strict κ target) :
    ⊢ intersection_registered γ κ n -∗ entry_borrow_alive γa γ κ n B Pb -∗
      indexed_borrow_own γ κ i 1 .stored -∗ slice borN i P -∗ count_ticket γ target 1 ={E}=∗
      entry_borrow_alive γa γ κ n (insert B i (.reborrowed target)) Pb ∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) ∗ ▷ P :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.indexed_reborrow_open γa γ κ target n B i Pb P E hE hstrict

/-- Refill the smaller slice with the delayed payload, return the full stored
fragment, and recover the unit ticket from the replaced accounting entry
(`model/reborrow.v:77–98`). -/
theorem indexed_reborrow_restore (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (B : BorrowMap) (i : SliceName) (Pb P : IProp GF) (E : CoPset) (hE : ↑borN ⊆ E) :
    ⊢ intersection_registered γ κ n -∗ entry_borrow_alive γa γ κ n B Pb -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗ ▷ P ={E}=∗
      entry_borrow_alive γa γ κ n (insert B i .stored) Pb ∗
      indexed_borrow_own γ κ i 1 .stored ∗ count_ticket γ target 1 :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.indexed_reborrow_restore γa γ κ target n B i Pb P E hE

variable [ElemG GF (constOF (Auth InheritanceGhost))]

/-- Locate the smaller live entry using the indexed fragment's registry
agreement and return it to the same live collection after restoring its slice
(`model/reborrow.v:70–98`). -/
theorem indexed_reborrow_restore_registered (γa γ : GName) (κ target : Lft)
    (I K : IntersectionMap) (i : SliceName) (P : IProp GF)
    (hstrict : lft_strict κ target)
    (covered : ∀ k n, lft_strict k target → get? I k = some n → get? K k = some n) :
    ⊢ own_intersections γ I -∗ alive_intersection_entries γa γ K -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗ ▷ P ={↑borN}=∗
      own_intersections γ I ∗ alive_intersection_entries γa γ K ∗
      indexed_borrow_own γ κ i 1 .stored ∗ count_ticket γ target 1 :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.indexed_reborrow_restore_registered γa γ κ target I K i P hstrict covered

/-- One ordered death step for a larger entry carrying a reborrow. After
emptying its box, restore the smaller entry and pass the delayed stored
fragment and remaining payload to the predecessor continuation. Add the
recovered unit to its returned count before finishing the larger entry
(`model/reborrow.v:70–98`, `model/creation.v:13–56`). -/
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
      alive_intersection_entries γa γ liveKeys ∗ entry_dead n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lifetime_entry_kill_reborrow γa γ κ target n B I deadKeys
    liveKeys i P Pb Pi count hstrict largerDead smallerLive

end IndexedBorrow

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

/-- Allocate a registry for the concrete entry family and the supplied atomic
authority name (`model/primitive.v:21–32`). -/
theorem lifetime_registry_init (γa : GName) (E : CoPset) :
    ⊢ |={E}=> ∃ γ, intersection_ctx γ (lifetime_entry (GF := GF) γa γ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lifetime_registry_init γa E

/-- Allocate empty borrow and inheritance storage and a zero count. The initial
death continuation returns the zero count fragment and threads the empty payload
(`model/faking.v:20–25,46–52`). -/
theorem lifetime_entry_init (γa γ : GName) (κ : Lft) (E : CoPset) :
    ⊢ |={E}=> ∃ n, entry_alive (GF := GF) γa γ κ n ∅ :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lifetime_entry_init γa γ κ E

/-- Specialize registry registration to the concrete entry. A fresh slot gets
the empty alive resource phase under the reduced mask. Reuse preserves the
registered resource phase (`model/faking.v:18–31,46–52`). -/
theorem lifetime_entry_register (γa γ : GName) (E : CoPset) (κ : Lft)
    (hE : ↑intersectionN ⊆ E) :
    ⊢ intersection_ctx γ (lifetime_entry (GF := GF) γa γ) ={E}=∗
      ∃ n, intersection_registered γ κ n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lifetime_entry_register γa γ E κ hE

/-- Kill one undelayed entry of the standalone model. A death witness rules
out open slices, and the zero authorities in `K` rule out reborrowed slices.
The entry's local death continuation returns the delayed inheritance payload
and the full count. Both surrounding maps are returned and the entry is rebuilt
with empty borrow slots, zero count, and filled inheritance slots
(`model/creation.v:13–56`). -/
theorem lifetime_entry_kill (γa γ : GName) (κ : Lft) (n : IntersectionNames) (B : BorrowMap)
    (I K : IntersectionMap) (E : CoPset) (hbor : ↑borN ⊆ E) (hinh : ↑inhN ⊆ E)
    (covered : ∀ κ' m, lft_strict κ κ' → get? I κ' = some m → get? K κ' = some m) :
    ⊢ own_intersections γ I -∗ intersection_entries (fun _ m => own_count m (● 0)) K -∗
      entry_alive (GF := GF) γa γ κ n B -∗ lft_dead γa κ ={E}=∗
      own_intersections γ I ∗ intersection_entries (fun _ m => own_count m (● 0)) K ∗ entry_dead n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lifetime_entry_kill γa γ κ n B I K E hbor hinh covered

/-- Process registered intersections containing `a` under the source's borrow
and inheritance masks (`model/creation.v:58–107`). Strict supermultisets supply
zero counts from entries that have already reached the dead phase. Each live
entry supplies the local death continuation in `entry_alive`. The registry
authority and the resources at keys outside the kill set are returned. -/
theorem intersection_kill_ordered (γa γ : GName) (I : IntersectionMap) (a : AtomicLft) :
    ⊢ lft_dead (GF := GF) γa ({a} : Lft) -∗ own_intersections γ I -∗
      intersection_entries (lifetime_entry γa γ) I ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗
      intersection_entries (fun _ n => entry_dead n) (intersection_kill_set I a) ∗
      intersection_entries (lifetime_entry γa γ)
        (PartialMap.difference I (intersection_kill_set I a)) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.intersection_kill_ordered γa γ I a

/-- End a singleton and close both invariants of the standalone model.
The step from `↑lftN` through the empty mask makes the delayed registry entries
available to the ordered pass (`model/creation.v:128–178`). The registry uses
the local continuation contract of `lifetime_entry` throughout. -/
theorem lifetime_end_singleton (γa γ : GName) (a : AtomicLft) :
    ⊢ atomic_ctx (GF := GF) γa -∗ intersection_ctx γ (lifetime_entry γa γ) -∗
      lft_tok γa 1 ({a} : Lft) ={↑lftN}[∅]▷=∗ lft_dead γa ({a} : Lft) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lifetime_end_singleton γa γ a

/-- A registry lookup under the proper-submultiset filter retains the original
ghost names. -/
theorem strict_subintersections_lookup (I : IntersectionMap) (κ k : Lft) (m : IntersectionNames) :
    get? (strict_subintersections I κ) k = some m ↔ lft_strict k κ ∧ get? I k = some m :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.strict_subintersections_lookup I κ k m

/-- Unfold the recursive live entry at one key. The recursive references are
only to proper submultisets (`model/definitions.v:150–162`). -/
theorem recursive_entry_alive_unfold (γa γ : GName) (κ : Lft) (n : IntersectionNames) :
    recursive_entry_alive (GF := GF) γa γ κ n =
      recursive_entry_alive_body γa γ κ (fun k _ => recursive_entry_alive γa γ k) n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_entry_alive_unfold γa γ κ n

/-- Allocate an empty live entry with a zero-count continuation. This allocates
entry resources before registration (`model/faking.v:15–52`). -/
theorem recursive_entry_alive_init (γa γ : GName) (κ : Lft) (E : CoPset) :
    ⊢ |={E}=> ∃ n, recursive_entry_alive (GF := GF) γa γ κ n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_entry_alive_init γa γ κ E

theorem smaller_live_entries_filter (γa γ : GName) (κ : Lft) (I : IntersectionMap) :
    smaller_live_entries (GF := GF) κ (fun k _ => recursive_entry_alive γa γ k) I ⊣⊢
      intersection_entries (recursive_entry_alive γa γ) (strict_subintersections I κ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.smaller_live_entries_filter γa γ κ I

/-- Extend a predecessor continuation with a real indexed restoration. At
the registry supplied when the wand runs, it restores the smaller entry,
delays the returned stored fragment for the predecessor, and adds the
recovered unit to the predecessor's count (`model/reborrow.v:70–98`). -/
theorem recursive_death_shift_reborrow (γa γ : GName) (κ target : Lft) (n : IntersectionNames)
    (i : SliceName) (P Pb Pi : IProp GF) (count : Nat) (hstrict : lft_strict κ target) :
    ⊢ intersection_registered γ target n -∗
      indexed_borrow_own γ κ i 1 (.reborrowed target) -∗ slice borN i P -∗
      recursive_death_shift γa γ target n (fun k _ => recursive_entry_alive γa γ k)
        iprop(indexed_borrow_own γ κ i 1 .stored ∗ Pb) Pi count -∗
      recursive_death_shift γa γ target n (fun k _ => recursive_entry_alive γa γ k)
        iprop(P ∗ Pb) Pi (count + 1) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_death_shift_reborrow γa γ κ target n i P Pb Pi count hstrict

/-- Kill a live entry against the current registry, returning the strictly
smaller live entries and the processed dead entries. The latter supply zero
counts for all registered strict supersets (`model/creation.v:13–56`). -/
theorem recursive_lifetime_entry_kill (γa γ : GName) (I D : IntersectionMap) (κ : Lft)
    (n : IntersectionNames)
    (covered : ∀ k m, lft_strict κ k → get? I k = some m → get? D k = some m) :
    ⊢ own_intersections γ I -∗ intersection_entries (fun _ m => entry_dead m) D -∗
      smaller_live_entries κ (fun k _ => recursive_entry_alive (GF := GF) γa γ k) I -∗
      recursive_entry_alive γa γ κ n -∗ lft_dead γa κ ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ m => entry_dead m) D ∗
      smaller_live_entries κ (fun k _ => recursive_entry_alive γa γ k) I ∗ entry_dead n :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_lifetime_entry_kill γa γ I D κ n covered

/-- Process an upward-closed submap with a death witness at each key. From
the pre-update atomic phase and the descending order, each live step gets
all registered strict subintersections and recovers them with any restored
borrows. The complement retains its pre-update phase (`model/creation.v:58–101`). -/
theorem recursive_intersection_kill_ordered (γa γ : GName) (A : AtomicMapF Bool) (I K : IntersectionMap)
    (registered : K ⊆ I)
    (upward : ∀ κ n k m, get? K κ = some n → lft_strict κ k → get? I k = some m → get? K k = some m) :
    ⊢ (□ ∀ κ n (_ : get? K κ = some n), lft_dead (GF := GF) γa κ) -∗
      own_intersections γ I -∗
      intersection_entries (recursive_lifetime_entry γa γ A) I ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ n => entry_dead n) K ∗
      intersection_entries (recursive_lifetime_entry γa γ A) (PartialMap.difference I K) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_intersection_kill_ordered γa γ A I K registered upward

instance recursive_lifetime_ctx_persistent (γa γ : GName) :
    Persistent (recursive_lifetime_ctx (GF := GF) γa γ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_lifetime_ctx_persistent γa γ

/-- Allocate the initially empty combined management invariant
(`model/primitive.v:21–32`). -/
theorem recursive_lifetime_ctx_init (E : CoPset) :
    ⊢ |={E}=> ∃ γa γ, recursive_lifetime_ctx (GF := GF) γa γ :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_lifetime_ctx_init E

/-- Update the singleton authority, take one later step, run the recursive
pass, and close the combined management invariant (`model/creation.v:128–178`). -/
theorem recursive_lifetime_end_singleton (γa γ : GName) (a : AtomicLft) :
    ⊢ recursive_lifetime_ctx (GF := GF) γa γ -∗
      lft_tok γa 1 ({a} : Lft) ={↑lftN}[∅]▷=∗ lft_dead γa ({a} : Lft) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_lifetime_end_singleton γa γ a

/-- Create a fresh singleton with a boxed ending wand that runs the recursive
pass in the same management invariant (`model/creation.v:109–178`). -/
theorem recursive_lifetime_create (γa γ : GName) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx (GF := GF) γa γ ={E}=∗ ∃ a : AtomicLft, lft_tok γa 1 ({a} : Lft) ∗
      □ (lft_tok γa 1 ({a} : Lft) ={↑lftN}[∅]▷=∗ lft_dead γa ({a} : Lft)) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.recursive_lifetime_create γa γ E hE

end Entry

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]

local bi (IProp GF)

instance lft_tok_fractional (γ : GName) (κ : Lft) :
    Fractional (fun q => lft_tok (GF := GF) γ q κ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_tok_fractional γ κ

instance lft_tok_as_fractional (γ : GName) (q : Qp) (κ : Lft) {ioΦ ioq : InOut} :
    AsFractional (lft_tok (GF := GF) γ q κ) ioΦ (fun p => lft_tok γ p κ) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := lft_tok_fractional γ κ

instance lft_dead_persistent (γ : GName) (κ : Lft) : Persistent (lft_dead (GF := GF) γ κ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_dead_persistent γ κ

instance lft_tok_timeless (γ : GName) (q : Qp) (κ : Lft) : Timeless (lft_tok (GF := GF) γ q κ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_tok_timeless γ q κ

instance lft_dead_timeless (γ : GName) (κ : Lft) : Timeless (lft_dead (GF := GF) γ κ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_dead_timeless γ κ

theorem lft_tok_sep (γ : GName) (q : Qp) (κ κ' : Lft) :
    lft_tok γ q κ ∗ lft_tok γ q κ' ⊣⊢ lft_tok γ q (lft_intersect κ κ') :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_tok_sep γ q κ κ'

theorem lft_dead_or (γ : GName) (κ κ' : Lft) :
    lft_dead γ κ ∨ lft_dead γ κ' ⊣⊢ lft_dead γ (lft_intersect κ κ') :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_dead_or γ κ κ'

theorem lft_tok_dead (γ : GName) (q : Qp) (κ : Lft) :
    ⊢ lft_tok γ q κ -∗ lft_dead γ κ -∗ False :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_tok_dead γ q κ

theorem lft_tok_static (γ : GName) (q : Qp) : ⊢ lft_tok γ q static :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_tok_static γ q

theorem lft_dead_static (γ : GName) : ⊢ lft_dead γ static -∗ False :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.lft_dead_static γ

variable {hlc : HasLC} [InvGS_gen hlc GF]

instance atomic_ctx_persistent (γ : GName) : Persistent (atomic_ctx (GF := GF) γ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.atomic_ctx_persistent γ

/-- Initialize the empty atomic authority under the management invariant. -/
theorem atomic_ctx_init (E : CoPset) : ⊢ |={E}=> ∃ γ, atomic_ctx (GF := GF) γ :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.atomic_ctx_init E

/-- Allocate a fresh singleton lifetime. The boxed end rule consumes the full token
and closes the management invariant before returning the dead witness. -/
theorem atomic_lft_create (γ : GName) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ atomic_ctx γ ={E}=∗ ∃ κ, lft_tok γ 1 κ ∗
      □ (lft_tok γ 1 κ ={↑lftN}[∅]▷=∗ lft_dead γ κ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.atomic_lft_create γ E hE

end Silmaril.Semantics.Rust.RustBelt.Lifetime
