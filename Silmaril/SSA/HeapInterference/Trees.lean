module

public import Silmaril.SSA.HeapInterference.Typing

import Silmaril.Proofs.SSA.HeapInterference.Trees

/-! # Denotations and name support
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Immediate return has no actions. -/
theorem den_done (γ : (model 𝔸).env ctx) :
    (done 𝔸).den γ = Tree.thrF (Tree.ret PUnit.unit : Code 𝔸) :=
  Proofs.den_done γ

/-- Writing denotes a single heap operation before return. -/
theorem den_write (γ : (model 𝔸).env ctx) (n : ℕ) :
    (write 𝔸 n).den γ = Tree.thrF (store γ.2 n) :=
  Proofs.den_write γ n

/-- The two unit binders leave the denotation of the continuation unchanged. -/
theorem den_refill (γ : (model 𝔸).env ctx) (p q : Option ℕ) {r : Region 𝔸} {k : Code 𝔸}
    (hr : r.den γ = Tree.thrF k) :
    (refill p q r).den γ = Tree.thrF (giveUp γ.2 p (takeBack γ.2 q k)) :=
  Proofs.den_refill γ p q hr

/-- Neither an unspecified value nor a numeral needs another known name. -/
theorem family_support (l : 𝔸) (p : Option ℕ) : supp (family l p) ⊆ {l} :=
  Proofs.family_support l p

/-- The address suffices to support the result. -/
theorem done_support (l : 𝔸) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (Tree.ret .unit : Code 𝔸) :=
  Proofs.done_support l

/-- The address suffices to support the write. -/
theorem store_support (l : 𝔸) (n : ℕ) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (store l n) :=
  Proofs.store_support l n

/-- The inhale needs no additional known names. -/
theorem takeBack_support (l : 𝔸) (q : Option ℕ) {k : Code 𝔸}
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k) :
    Supports (↑({l} : Finset 𝔸) : Set 𝔸) (takeBack l q k) :=
  Proofs.takeBack_support l q hk

/-- The exhale needs no additional known names. -/
theorem giveUp_support (l : 𝔸) (p : Option ℕ) {k : Code 𝔸}
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k) :
    Supports (↑({l} : Finset 𝔸) : Set 𝔸) (giveUp l p k) :=
  Proofs.giveUp_support l p hk

end SSA.HeapInterference
