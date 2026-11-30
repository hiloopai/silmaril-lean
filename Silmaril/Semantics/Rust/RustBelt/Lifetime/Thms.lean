module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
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
