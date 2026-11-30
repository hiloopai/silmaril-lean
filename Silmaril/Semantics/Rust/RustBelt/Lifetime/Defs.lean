module

public import Iris.Algebra.Csum
public import Iris.Algebra.Heap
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
