module

public import Silmaril.SSA.WriteExcursion.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolGoals.Defs
import Silmaril.Proofs.SSA.WriteExcursion.Fresh
import Silmaril.Proofs.SSA.WriteExcursion.Schema
import Silmaril.Proofs.SSA.WriteExcursion.Meaning
import Silmaril.Proofs.SSA.WriteExcursion.History

/-! # A changing write across havoc of one independently owned cell

**Neel Krishnaswami** gives the original concurrent SSA schemata in
`notes/concurrent/equations.md` §§4.7–4.8 of *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. The later *Current model*
exposition is at `1eabe0e321b0c303a8405ad3c13431e4d40012a0`.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[the earlier derivations](../../../docs/ssa/ssa-v2/comparisons/havoc-derivations.md).
The proofs here are independent Silmaril work in the original concurrent table.

All derivability statements use the full concurrent calculus at the
specified flag. The [guide](../../../docs/ssa/ssa-v2/comparisons/write-excursion.md)
explains the guards and the distinction from base equations and S8.

* `fresh` exchanges a write with full havoc beneath allocation.
* `binary_iff` and `schema_iff` reduce exchange for a pre-owned
  destination to one restoring equation. Its derivability remains open.
* `History.compare_iff` compares finite histories at their last resets.
  `Observer.loses_of_separates` shows what a separating model would
  have to witness. No such model is assumed for the reductions.

See the [examples](../../../tests/ssa/WriteExcursion/Client.lean). -/

public section

namespace SSA.WriteExcursion

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
variable {Γ : Ctx sig} {k : sig.LTy}
variable {x y : Key Γ} {u v w : Word Γ} {Q : Assn (model A) Γ}
  {F P : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k} {b : Bool}
  {s t : CTm (thr A) Γ k .reg} {ε : Fx}

/-- An enclosing allocation permits all three placements in the original
table. Both values are parameters before the allocation. The suffix can
use the allocated address and the actual write response. -/
theorem fresh (m : Placement) (cell : Q.Entails (ptAny x)) (u v : Word Γ)
    {r : CTm (thr A) (.unit :: .base .loc :: Γ) k .reg}
    (hr : D (.reg .part L.wk.wk r
      (input Q.wk (pt (.var .z) v.wk) F.wk).wk ε)) :
    D (.eqReg b L (.op SEOp.alloc u (m.region Q.wk .write (.pair (.var .z) v.wk) r))
      (.op SEOp.alloc u (Placement.after.region Q.wk .write (.pair (.var .z) v.wk) r))
      ((liftA T Q).star F)) :=
  Proofs.fresh m cell u v hr

/-- When y is obtained by allocating u, the restoring excursion itself
can be erased, even when the continuation publishes y or uses its contents. -/
theorem fresh_visit (x : Key Γ) (u v : Word Γ)
    {s : CTm (thr A) (.base .loc :: Γ) k .reg}
    (h : D (.reg .part L.wk s (known x.wk (.var .z) u.wk) ε)) :
    D (.eqReg b L (.op SEOp.alloc u (visit x.wk (.var .z) u.wk v.wk s))
      (.op SEOp.alloc u (reset x.wk s)) (liftA T (ptAny x))) :=
  Proofs.fresh_visit x u v h

/-- Both sides of Test admit the stated partial typing for every input. -/
theorem typed (x y : Key Γ) (a u v : Word Γ) :
    D (.reg .part (retTy (owned x y)) (visit x y u v done) (start x y a u) Fx.none) ∧
      D (.reg .part (retTy (owned x y)) (reset x done) (start x y a u) Fx.none) :=
  Proofs.typed x y a u v

/-- Open standard pools agree even when the incoming value of x is
unknown. This conclusion is semantic and does not assert Test. -/
theorem pools (x y : Key Γ) (u v : Word Γ) :
    PoolEqAt (visit (A := A) x y u v done) (reset x done) (known x y u) :=
  Proofs.pools x y u v

/-- One unit-return round trip, from two exact cells to ownership of
two cells of arbitrary contents, tests exchange at all split frames
and partially typed continuations. The initializer a is arbitrary. -/
theorem test_iff (a : Word Γ) : Test A b x y a u v ↔ Exchange A b x y u v :=
  Proofs.test_iff a

/-- Transport the exact-cell test by any well-sorted pure substitution. -/
theorem specialize {a : Word Γ} {Δ : Ctx sig} (h : Test A b x y a u v) (σ : Subst Γ Δ) :
    Test A b (x.subst σ) (y.subst σ) (a.subst σ) (u.subst σ) (v.subst σ) :=
  Proofs.specialize h σ

namespace Exchange

/-- Writing the value already present commutes with reset. -/
theorem refl (u : Word Γ) : Exchange A b x y u u :=
  Proofs.refl u

/-- Restore the old value to reverse any established exchange. -/
theorem symm (h : Exchange A b x y u v) : Exchange A b x y v u :=
  Proofs.symm h

/-- Compose two established exchanges using overwrite. -/
theorem trans (h : Exchange A b x y u v) (g : Exchange A b x y v w) :
    Exchange A b x y u w :=
  Proofs.trans h g

end Exchange

/-- A finite string of restoring writes and resets depends only on its
last visit. This binary absorption needs no exchange hypothesis. -/
theorem last (v w : Word Γ) (h : D (.reg .part L s (known x y u) ε)) :
    D (.eqReg b L (visit x y u v (visit x y u w s)) (visit x y u w s) (known x y u)) :=
  Proofs.last v w h

/-- A single original equation over two free addresses and no frame
characterizes both directions for all address terms in every context. -/
theorem binary_iff :
    Test A b (.var (.s .z) : Key [.base .loc, .base .loc]) (.var .z)
      (numT 0) (numT 0) (numT 1) ↔
    ∀ (Δ : Ctx sig) (x y : Key Δ),
      Exchange A b x y (numT 0) (numT 1) ∧ Exchange A b x y (numT 1) (numT 0) :=
  Proofs.binary_iff

/-- Giving the temporary value a single free variable tests every
pair of old and new values, including pointers. -/
theorem symbolic_iff :
    Test A b (.var (.s (.s .z)) : Key [.base .val, .base .loc, .base .loc])
      (.var (.s .z)) (numT 0) (numT 0) (.var .z) ↔
    ∀ (Δ : Ctx sig) (x y : Key Δ) (u v : Word Δ), Exchange A b x y u v :=
  Proofs.symbolic_iff

/-- For a reset of x ↦ −, an original derivation for just two addresses
and one temporary word characterizes exchange at the split suffix contract.
The general input does not name the old word, and the argument can be
any pure pair-valued term. This theorem does not assert the test. -/
theorem schema_iff :
    Test A b (.var (.s (.s .z)) : Key [.base .val, .base .loc, .base .loc])
      (.var (.s .z)) (numT 0) (numT 0) (.var .z) ↔ Schema A b :=
  Proofs.schema_iff

namespace History

variable {h g : History Γ} {z : Word Γ}

/-- A straight-line history is partially typed if the suffix is, with
the same two addresses and the final word on y. -/
theorem typed (h : History Γ) (u : Word Γ)
    (hs : D (.reg .part L s (known x y (h.summary u).2) ε)) :
    D (.reg .part L (h.run x y s) (known x y u) Fx.none) :=
  Proofs.typed_history h u hs

/-- Keep just the final word on y and, if there is a reset, the word
on y at the last reset. This derivation has no exchange premise. -/
theorem normalize (h : History Γ) (u : Word Γ)
    (hs : D (.reg .part L s (known x y (h.summary u).2) ε)) :
    D (.eqReg b L (h.run x y s) (normal x y (h.summary u) s) (known x y u)) :=
  Proofs.normalize h u hs

/-- Agreement at the last reset up to exchange suffices under any
suffix partially typed for the common final word. -/
theorem compare (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (e : Exchange A b x y v w) (hs : D (.reg .part L s (known x y z) ε)) :
    D (.eqReg b L (h.run x y s) (g.run x y s) (known x y u)) :=
  Proofs.compare l r e hs

/-- Both histories reset x and finish with the same pure word z on y.
At the weak unit exit, their original equation holds exactly when the
two words at their last resets admit exchange. The shared entry words
a and u and the common final word z are arbitrary. -/
theorem compare_iff (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (a : Word Γ) :
    D (.eqReg b (retTy (owned x y)) (h.run x y done) (g.run x y done) (start x y a u)) ↔
      Exchange A b x y v w :=
  Proofs.compare_iff l r a

end History

namespace Observer

universe i

variable {X : Type i} {O : Observer Γ X} {h g : History Γ} {a z : Word Γ}

/-- Any separating relational observation respecting the original equations
must lose all accepting completions by one final store when a reset is
inserted at a reachable state. The order v, w records the direction
of separation. -/
theorem loses_of_separates (ok : O.Respects A b x y a u)
    (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (yes : O.sees h u) (no : ¬ O.sees g u) : O.Loses u v w z :=
  Proofs.loses ok l r yes no

/-- If the two resets admit the identity transition on the entire observer
state, including hidden history, there is no separation. Only the two
words present at the respective last resets need this property. -/
theorem agrees (ok : O.Respects A b x y a u)
    (l : h.summary u = (some v, z)) (r : g.summary u = (some w, z))
    (left : ∀ q, O.havoc v q q) (right : ∀ q, O.havoc w q q) :
    O.sees h u ↔ O.sees g u :=
  Proofs.agrees ok l r left right

end Observer

end SSA.WriteExcursion
