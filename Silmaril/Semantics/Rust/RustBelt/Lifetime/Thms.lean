module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode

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
