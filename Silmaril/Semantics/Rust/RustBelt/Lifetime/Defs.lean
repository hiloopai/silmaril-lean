module

public import Iris.Algebra.Csum
public import Iris.Algebra.Agree
public import Iris.Algebra.Heap
public import Iris.Algebra.LeibnizSet
public import Iris.Algebra.Lib.TimeReceipts
public import Iris.BI.BigOp.BigSepMap
public import Iris.BI.Lib.Fractional
public import Iris.Instances.Lib.Invariants
public import Iris.Instances.Lib.Boxes
public import Iris.Std.GenMultiSetsInstances
public import Iris.Std.HeapInstances

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.BI Iris.Algebra Auth

/-- Atomic lifetime names are positive, as in the POPL 2018 artifact. -/
abbrev AtomicLft := Pos

/-- Intersection retains multiplicities of atomic lifetimes. -/
abbrev Lft := ListPerm AtomicLft

def static : Lft := ∅

def lft_intersect (κ κ' : Lft) : Lft := κ ⊎ κ'

def lftN : Namespace := nroot .@ "lft"

def mgmtN : Namespace := lftN .@ "mgmt"

/-- The namespace of the standalone intersection registry. The artifact combines
both authorities in `mgmtN` (`model/definitions.v:179–185`). -/
def intersectionN : Namespace := lftN .@ "intersection"

theorem intersectionN_disjoint_mgmtN : intersectionN ## mgmtN :=
  ndot_ne_disjoint lftN (show "intersection" ≠ "mgmt" by decide)

private def sortAtoms (l : List AtomicLft) : List AtomicLft :=
  l.mergeSort fun a b => decide (a.toNat ≤ b.toNat)

private theorem sortAtoms_perm (l : List AtomicLft) : (sortAtoms l).Perm l :=
  List.mergeSort_perm _ _

private theorem sortAtoms_sorted (l : List AtomicLft) :
    (sortAtoms l).Pairwise (fun a b => decide (a.toNat ≤ b.toNat)) := by
  apply List.pairwise_mergeSort
  · simpa using fun a b c => @Nat.le_trans (Pos.toNat a) (Pos.toNat b) (Pos.toNat c)
  · intro a b
    simpa using Nat.le_total (Pos.toNat a) (Pos.toNat b)

/-- Canonical representation of a multiset key. Sorting retains every occurrence. -/
@[no_expose] def intersectionKey (κ : Lft) : List AtomicLft :=
  Quotient.lift (s := List.isSetoid AtomicLft) sortAtoms (fun l r h =>
    List.Perm.eq_of_pairwise
      (fun _ _ _ _ hab hba =>
        Pos.Pos_toNat_inj (Nat.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba)))
      (sortAtoms_sorted l) (sortAtoms_sorted r)
      ((sortAtoms_perm l).trans (h.trans (sortAtoms_perm r).symm))) κ

theorem intersectionKey_spec (κ : Lft) : ListPerm.ofList (intersectionKey κ) = κ :=
  ListPerm.ind (fun l => Quotient.sound (sortAtoms_perm l)) κ

scoped instance intersectionOrd : Ord Lft := ⟨compareOn intersectionKey⟩

scoped instance intersectionTransOrd : _root_.Std.TransOrd Lft :=
  inferInstanceAs (_root_.Std.TransCmp (compareOn intersectionKey))

scoped instance intersectionLawfulEqOrd : _root_.Std.LawfulEqOrd Lft where
  eq_of_compare h := by
    have hkey := _root_.Std.LawfulEqOrd.eq_of_compare
      (show compare (intersectionKey _) (intersectionKey _) = .eq from h)
    simpa only [intersectionKey_spec] using congrArg ListPerm.ofList hkey
  compare_self := _root_.Std.ReflOrd.compare_self (α := List AtomicLft)

/-- The three ghost names attached to an intersection in `model/definitions.v:31–40`
of the POPL 2018 artifact (revision `eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`). -/
structure IntersectionNames where
  borrow : GName
  count : GName
  inheritance : GName

abbrev IntersectionMapF (V : Type) := Std.ExtTreeMap Lft V compare

abbrev IntersectionMap := IntersectionMapF IntersectionNames

abbrev IntersectionAgree := Agree (DiscreteO IntersectionNames)

abbrev IntersectionGhostMap := IntersectionMapF IntersectionAgree

/-- The affected submap, whose domain is `kill_set` in `model/creation.v:103–107`. -/
def intersection_kill_set (I : IntersectionMap) (a : AtomicLft) : IntersectionMap :=
  Iris.Std.PartialMap.filter (fun κ _ => decide (0 < MultiSet.multiplicity a κ)) I

/-- Encode the registry values as agreement resources (`to_ilftUR`). -/
def to_intersection_map (I : IntersectionMap) : IntersectionGhostMap :=
  Iris.Std.PartialMap.map (M := IntersectionMapF) (fun (n : IntersectionNames) => toAgree (DiscreteO.mk n)) I

section IntersectionRegistry

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth IntersectionGhostMap))]

/-- The intersection authority `own_ilft_auth` in `model/definitions.v:93–94`. -/
def own_intersections (γ : GName) (I : IntersectionMap) : IProp GF :=
  iOwn (F := constOF (Auth IntersectionGhostMap)) γ (● (to_intersection_map I))

/-- The persistent agreement fragment shared by `own_bor`, `own_cnt` and `own_inh`
in `model/definitions.v:96–110`. -/
def intersection_registered (γ : GName) (κ : Lft) (n : IntersectionNames) : IProp GF :=
  iOwn (F := constOF (Auth IntersectionGhostMap)) γ
    (◯ (PartialMap.singleton (M := IntersectionMapF) (V := IntersectionAgree)
      κ (toAgree (DiscreteO.mk n))))

/-- One resource per registered intersection, as in the domain big separation
in `model/definitions.v:179–183`. The entry family can use the registered names. -/
def intersection_entries (entry : Lft → IntersectionNames → IProp GF)
    (I : IntersectionMap) : IProp GF :=
  iprop([∗map] κ ↦ n ∈ I, entry κ n)

variable {hlc : HasLC} [InvGS_gen hlc GF]

/-- Standalone registry invariant with a caller-chosen entry family. -/
def intersection_ctx (γ : GName) (entry : Lft → IntersectionNames → IProp GF) : IProp GF :=
  inv intersectionN iprop(∃ I, own_intersections γ I ∗ intersection_entries entry I)

end IntersectionRegistry

/-- The artifact's `lft_stateR` and `alftUR` from `model/definitions.v`. -/
abbrev AtomicState := Csum Qp Unit

abbrev AtomicMapF (V : Type) := Std.ExtTreeMap AtomicLft V compare

abbrev AtomicMap := AtomicMapF AtomicState

abbrev alive (q : Qp) : AtomicState := .inl q

abbrev dead : AtomicState := .inr ()

/-- Encode the management map with full live entries and persistent dead entries. -/
def to_atomic_map (A : AtomicMapF Bool) : AtomicMap :=
  Iris.Std.PartialMap.map (M := AtomicMapF) (fun (b : Bool) => bif b then alive 1 else dead) A

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]

abbrev own_atomic (γ : GName) (a : Auth AtomicMap) : IProp GF :=
  iOwn (F := constOF (Auth AtomicMap)) γ a

abbrev atomic_frag (γ : GName) (a : AtomicLft) (s : AtomicState) : IProp GF :=
  own_atomic γ (◯ (PartialMap.singleton a s : AtomicMap))

/-- Own one fractional fragment per occurrence of an atomic name. -/
noncomputable def lft_tok (γ : GName) (q : Qp) (κ : Lft) : IProp GF :=
  iprop([∗mset] a ∈ κ, atomic_frag γ a (alive q))

/-- One dead atomic constituent witnesses death of an intersection. -/
def lft_dead (γ : GName) (κ : Lft) : IProp GF :=
  iprop(∃ a : AtomicLft, ⌜a ∈ κ⌝ ∗ atomic_frag γ a dead)

variable {hlc : HasLC} [InvGS_gen hlc GF]

/-- The atomic authority in the management invariant from `model/definitions.v`. -/
def atomic_ctx (γ : GName) : IProp GF :=
  inv mgmtN iprop(∃ A : AtomicMapF Bool, own_atomic γ (● (to_atomic_map A)))

section Entry

open scoped Iris.Algebra.TimeReceipt

/-- Proper submultiset inclusion, the dependency relation in
`model/definitions.v:112–116,135–158`. -/
def lft_strict (κ κ' : Lft) : Prop := κ ⊆ κ' ∧ κ ≠ κ'

/-- Every strict submultiset has smaller cardinality, counting repetitions. -/
theorem lft_strict_size {κ κ' : Lft} (h : lft_strict κ κ') :
    FiniteMultiSet.size κ < FiniteMultiSet.size κ' := by
  have hsize := (congrArg FiniteMultiSet.size (disjUnion_difference_of_subseteq h.1)).trans FiniteMultiSet.size_disjUnion
  have hne : FiniteMultiSet.size (κ' \ κ) ≠ 0 := fun hz =>
    h.2 (by simpa only [FiniteMultiSet.size_eq_zero_iff.mp hz, disjUnion_empty_right] using (disjUnion_difference_of_subseteq h.1).symm)
  omega

theorem lft_strict_wf : WellFounded lft_strict :=
  Subrelation.wf (fun h => lft_strict_size h)
    (InvImage.wf (FiniteMultiSet.size : Lft → Nat) Nat.lt_wfRel.wf)

def borN : Namespace := lftN .@ "bor"

def inhN : Namespace := lftN .@ "inh"

/-- The three slice states of `model/definitions.v:25–29`. -/
inductive BorrowState where
  | stored
  | opened (q : Qp)
  | reborrowed (target : Lft)

abbrev SliceMap (V : Type) := Std.ExtTreeMap SliceName V compare
abbrev BorrowMap := SliceMap BorrowState
abbrev BorrowGhostState := Qp × Agree (DiscreteO BorrowState)
abbrev BorrowGhostMap := SliceMap BorrowGhostState
abbrev InheritanceSet := Std.ExtTreeSet SliceName compare
abbrev InheritanceGhost := DisjointLeibnizSet InheritanceSet

def borrow_filled : BorrowState → Bool
  | .stored => true
  | _ => false

/-- The fraction and agreed state at one slice of `borUR`
(`model/definitions.v:41,80,194–195`). -/
def borrow_ghost_state (q : Qp) (s : BorrowState) : BorrowGhostState :=
  (q, toAgree (DiscreteO.mk s))

/-- Borrow authority records the full fraction and agreed state at each slice
(`to_borUR`, `model/definitions.v:80`). -/
def to_borrow_map (B : BorrowMap) : BorrowGhostMap :=
  Iris.Std.PartialMap.map (M := SliceMap) (borrow_ghost_state 1) B

/-- Materialize the finite inheritance set as a box map with a uniform flag. -/
def inheritance_flags (S : InheritanceSet) (filled : Bool) : SliceMap Bool :=
  Iris.Std.PartialMap.map (M := SliceMap) (fun _ => filled) S.inner

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF]

abbrev own_borrow (n : IntersectionNames) (x : Auth BorrowGhostMap) : IProp GF :=
  iOwn (F := constOF (Auth BorrowGhostMap)) n.borrow x

abbrev own_count (n : IntersectionNames) (x : Auth Nat) : IProp GF :=
  iOwn (F := constOF (Auth Nat)) n.count x

abbrev own_inheritance (n : IntersectionNames) (x : Auth InheritanceGhost) : IProp GF :=
  iOwn (F := constOF (Auth InheritanceGhost)) n.inheritance x

/-- Indexed borrow ownership at the registered borrow name. The stored case
is `idx_bor_own` (`model/definitions.v:96–100,192–195`). The reborrowed
case is the fragment retained by `raw_bor_unnest` for restoration
(`model/reborrow.v:41–44,77–83`). -/
def indexed_borrow_own (γ : GName) (κ : Lft) (i : SliceName) (q : Qp)
    (s : BorrowState) : IProp GF :=
  iprop(∃ n, intersection_registered γ κ n ∗
    own_borrow n (◯ (PartialMap.singleton i (borrow_ghost_state q s) : BorrowGhostMap)))

/-- A reborrow ticket uses the count name registered for its target
(`own_cnt`, `model/definitions.v:102–105`). -/
def count_ticket (γ : GName) (κ : Lft) (count : Nat) : IProp GF :=
  iprop(∃ n, intersection_registered γ κ n ∗ own_count n (◯ count))

/-- Opened slices hold their lifetime fraction. Reborrowed slices hold a unit
ticket at the strictly larger intersection (`model/definitions.v:112–117`). -/
noncomputable def borrow_accounting (γa γ : GName) (κ : Lft) : BorrowState → IProp GF
  | .stored => iprop(True)
  | .opened q => lft_tok γa q κ
  | .reborrowed κ' => iprop(⌜lft_strict κ κ'⌝ ∗ count_ticket γ κ' 1)

/-- Live borrow storage at a known map, the body of `lft_bor_alive`
(`model/definitions.v:119–123`). -/
noncomputable def entry_borrow_alive (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) (Pb : IProp GF) : IProp GF :=
  iprop(own_borrow n (● to_borrow_map B) ∗
    box borN (Iris.Std.PartialMap.map (M := SliceMap) borrow_filled B) Pb ∗
    ([∗map] _i ↦ s ∈ B, borrow_accounting γa γ κ s))

/-- Dead borrow storage keeps the same slice keys, all in the stored state
with empty box slots (`model/definitions.v:125–128`). -/
def entry_borrow_dead (n : IntersectionNames) : IProp GF :=
  iprop(∃ (B : BorrowMap) (P : IProp GF),
    ⌜∀ i s, get? B i = some s → s = .stored⌝ ∗
    own_borrow n (● to_borrow_map B) ∗ box borN (Iris.Std.PartialMap.map (M := SliceMap) (fun _ => false) B) P)

/-- The disjoint inheritance authority and its uniformly empty or filled box
(`model/definitions.v:130–133`). -/
def entry_inheritance (n : IntersectionNames) (filled : Bool) (P : IProp GF) : IProp GF :=
  iprop(∃ S : InheritanceSet, own_inheritance n (● DisjointLeibnizSet.valid S) ∗
    box inhN (inheritance_flags S filled) P)

/-- Alive entry with a local death continuation. Its inputs are dead borrow
storage, the delayed borrow payload, and a death witness. It must return the
borrow storage, the delayed inheritance payload, and the complete count under
the borrow mask. The artifact's `lft_vs_go` also threads registry authority and
the alive strict subintersections (`model/definitions.v:135–158`). -/
noncomputable def entry_alive (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (B : BorrowMap) : IProp GF :=
  iprop(∃ (Pb Pi : IProp GF) (count : Nat),
    entry_borrow_alive γa γ κ n B Pb ∗
    own_count n (● count) ∗
    (entry_borrow_dead n -∗ ▷ Pb -∗ lft_dead γa κ ={↑borN}=∗
      entry_borrow_dead n ∗ ▷ Pi ∗ own_count n (◯ count)) ∗
    entry_inheritance n false Pi)

/-- The alive entries available to a death continuation. Coverage of the
registered strict subintersections is a premise of the transition using them
(`model/definitions.v:135–139`, `model/creation.v:17–19,40–50`). -/
noncomputable def alive_intersection_entries (γa γ : GName) (K : IntersectionMap) : IProp GF :=
  intersection_entries (fun κ n => iprop(∃ B, entry_alive γa γ κ n B)) K

/-- A death continuation over a fixed registry and its supplied live
subintersections (`model/definitions.v:135–148`). The count authority lives
outside this wand, alongside the dying entry's borrow and inheritance storage. -/
noncomputable def entry_death_shift (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (I K : IntersectionMap) (Pb Pi : IProp GF) (count : Nat) : IProp GF :=
  iprop(own_intersections γ I -∗ alive_intersection_entries γa γ K -∗
    entry_borrow_dead n -∗ ▷ Pb -∗ lft_dead γa κ ={↑borN}=∗
    own_intersections γ I ∗ alive_intersection_entries γa γ K ∗
    entry_borrow_dead n ∗ ▷ Pi ∗ own_count n (◯ count))

/-- The dead entry retains borrow and inheritance storage and holds a zero
count authority (`model/definitions.v:164–168`). -/
def entry_dead (n : IntersectionNames) : IProp GF :=
  iprop(∃ Pi, entry_borrow_dead n ∗ own_count n (● 0) ∗ entry_inheritance n true Pi)

/-- Resource family for the standalone registry. The alive case describes the
entry's resource phase. A death witness may already exist while that entry is
waiting to be processed. -/
noncomputable def lifetime_entry (γa γ : GName) (κ : Lft) (n : IntersectionNames) : IProp GF :=
  iprop((∃ B, entry_alive γa γ κ n B) ∨ (lft_dead γa κ ∗ entry_dead n))

/-- Registered strict submultisets, with their original ghost names. -/
noncomputable def strict_subintersections (I : IntersectionMap) (κ : Lft) : IntersectionMap :=
  Iris.Std.PartialMap.filter (fun k _ => @decide (lft_strict k κ) (Classical.propDecidable _)) I

/-- The continuation's live resources are indexed by strict submultisets of
the dying entry. Quantification over the inclusion proof makes the restriction
explicit to Lean's well-founded recursion (`model/definitions.v:135–139`). -/
def smaller_live_entries (κ : Lft) (smaller : ∀ k, lft_strict k κ → IntersectionNames → IProp GF)
    (I : IntersectionMap) : IProp GF :=
  intersection_entries (fun k m => iprop(∀ h : lft_strict k κ, smaller k h m)) I

/-- The predecessor wand works for every registry. Its cross-entry input and
output refer to the same map and return the smaller entries with updated storage.
The count authority is held separately, as in `lft_vs_go` after opening its existential. -/
def recursive_death_shift (γa γ : GName) (κ : Lft) (n : IntersectionNames)
    (smaller : ∀ k, lft_strict k κ → IntersectionNames → IProp GF)
    (Pb Pi : IProp GF) (count : Nat) : IProp GF :=
  iprop(∀ I : IntersectionMap,
    own_intersections γ I -∗ smaller_live_entries κ smaller I -∗ entry_borrow_dead n -∗
    ▷ Pb -∗ lft_dead γa κ ={↑borN}=∗
    own_intersections γ I ∗ smaller_live_entries κ smaller I ∗ entry_borrow_dead n ∗
    ▷ Pi ∗ own_count n (◯ count))

/-- One layer of `lft_inv_alive_go` (`model/definitions.v:150–155`). -/
noncomputable def recursive_entry_alive_body (γa γ : GName) (κ : Lft)
    (smaller : ∀ k, lft_strict k κ → IntersectionNames → IProp GF)
    (n : IntersectionNames) : IProp GF :=
  iprop(∃ (B : BorrowMap) (Pb Pi : IProp GF) (count : Nat),
    entry_borrow_alive γa γ κ n B Pb ∗ own_count n (● count) ∗
    recursive_death_shift γa γ κ n smaller Pb Pi count ∗ entry_inheritance n false Pi)

/-- The frozen alive-entry family, defined by well-founded recursion on proper
submultiset inclusion (`model/definitions.v:157–162`). -/
noncomputable def recursive_entry_alive (γa γ : GName) (κ : Lft) (n : IntersectionNames) : IProp GF :=
  lft_strict_wf.fix (C := fun _ => IntersectionNames → IProp GF)
    (recursive_entry_alive_body γa γ) κ n

/-- Atomic phase tests from `model/definitions.v:170–173`. -/
def lft_alive_in (A : AtomicMapF Bool) (κ : Lft) : Prop :=
  ∀ a, a ∈ κ → Iris.Std.PartialMap.get? A a = some true

def lft_dead_in (A : AtomicMapF Bool) (κ : Lft) : Prop :=
  ∃ a, a ∈ κ ∧ Iris.Std.PartialMap.get? A a = some false

/-- The registry keeps resource phases consistent with the atomic map. -/
noncomputable def recursive_lifetime_entry (γa γ : GName) (A : AtomicMapF Bool)
    (κ : Lft) (n : IntersectionNames) : IProp GF :=
  iprop((recursive_entry_alive γa γ κ n ∗ ⌜lft_alive_in A κ⌝) ∨
    (entry_dead n ∗ ⌜lft_dead_in A κ⌝))

variable {hlc : HasLC} [InvGS_gen hlc GF]

/-- Combined management invariant, with both authorities and the recursive
entry family at the same atomic phase (`model/definitions.v:179–185`). -/
noncomputable def recursive_lifetime_ctx (γa γ : GName) : IProp GF :=
  inv mgmtN iprop(∃ (A : AtomicMapF Bool) (I : IntersectionMap),
    own_atomic γa (● (to_atomic_map A)) ∗ own_intersections γ I ∗
    intersection_entries (recursive_lifetime_entry γa γ A) I)

end Entry

end Silmaril.Semantics.Rust.RustBelt.Lifetime
