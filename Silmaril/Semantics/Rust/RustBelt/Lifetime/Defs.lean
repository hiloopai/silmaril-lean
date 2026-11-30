module

public import Iris.Algebra.Csum
public import Iris.Algebra.Agree
public import Iris.Algebra.Heap
public import Iris.BI.BigOp.BigSepMap
public import Iris.BI.Lib.Fractional
public import Iris.Instances.Lib.Invariants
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

end Silmaril.Semantics.Rust.RustBelt.Lifetime
