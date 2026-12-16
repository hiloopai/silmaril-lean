module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Inst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

/-!
# An instance: the lock and `flip_at` on a concrete meaning (notes/concurrent/ra/cas.md 7.5)

The triples of `RA/Atomic/Lock.lean` and `RA/Atomic/Flip.lean` are for every meaning of formulas
with `LockFam` and `FlipSem`.  Here is one, at the level of the model, so that they are shown to
apply to something, and the closed statements that follow.

* `IFam 𝔸`: the families.  `lock c` is the family of a lock that protects the bit at `c`;
  `counter` that of a counter; `msg x` that of a message that carries the cell `x`.
* `IFml 𝔸`: the formulas, `bit c`, `pts c v`, `emp`, `bot`, `tok q k Q` and `star A B`.
* `iapp`: `lock(c)(0) = bit(c)`, `lock(c)(1) = emp`, and `⊥` at the other values; `counter(n)` is
  `emp` at a number; `msg(x)(1) = x ↦ 37`, and `emp` at the other values.
* `isem`: the meaning.  `bit c` is `bitAt c`, `pts c v` is `ptsTo c v`, `tok q k Q` is the token
  `atTok q k Q`, and `star` is the product.
* `iapp_smul`, `isem_smul`: both are equivariant.  `isem_mono`: the meaning grows with the view.
  `isem_precise_star`: a product of precise formulas is precise.
* `lockFam c`: `LockFam isem iapp (lock c) (bitAt c)`.  `flipSem`: `FlipSem isem iapp`.
* `flipAt_not_faults`: from any memory, at any view, no run of the RA pool on the machine of the
  stage from `flip_at` faults.  `flipAt_exits_bit`: a run that exits returns `0` or `1`.
* `closed_not_faults`, `closed_exits`: for a closed program with a triple from `emp`.
* `lockUse_not_faults`, `lockUse_exits_bit`: the same for a lock that protects one cell, used twice
  by one thread (`RA/Atomic/LockUse.lean`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.CASUse

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The families and the formulas -/

/-- The families of the instance. -/
inductive IFam (𝔸 : Type) : Type
  /-- the family of a lock that protects the bit at `c` -/
  | lock (c : 𝔸)
  /-- the family of a counter: a number, with nothing -/
  | counter
  /-- the family of a message with the cell `x`: `1` with `x ↦ 37`, another value with nothing -/
  | msg (x : 𝔸)

/-- The formulas of the instance. -/
inductive IFml (𝔸 : Type) : Type
  /-- `∃b ∈ {0, 1}. c ↦ b` -/
  | bit (c : 𝔸)
  /-- `c ↦ v` -/
  | pts (c : 𝔸) (v : Val 𝔸)
  /-- the empty part -/
  | emp
  /-- no part -/
  | bot
  /-- the token `at_q(k, Q)` -/
  | tok (q : ℚ) (k : 𝔸) (Q : IFam 𝔸)
  /-- `A ∗ B` -/
  | star (A B : IFml 𝔸)

/-- The action of a permutation on a family. -/
def IFam.perm (π : FinPerm 𝔸) : IFam 𝔸 → IFam 𝔸
  | .lock c => .lock (π c)
  | .counter => .counter
  | .msg x => .msg (π x)

omit [Infinite 𝔸] in
instance : Nominal 𝔸 (IFam 𝔸) where
  smul := IFam.perm
  one_smul Q := by cases Q <;> rfl
  mul_smul π σ Q := by cases Q <;> rfl
  exists_supports
    | .lock c => ⟨{c}, fun π hπ => congrArg IFam.lock (hπ c (by simp))⟩
    | .counter => ⟨∅, fun _ _ => rfl⟩
    | .msg x => ⟨{x}, fun π hπ => congrArg IFam.msg (hπ x (by simp))⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem IFam.smul_lock (π : FinPerm 𝔸) (c : 𝔸) : π • IFam.lock c = IFam.lock (π c) := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem IFam.smul_counter (π : FinPerm 𝔸) : π • (IFam.counter : IFam 𝔸) = IFam.counter :=
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem IFam.smul_msg (π : FinPerm 𝔸) (x : 𝔸) : π • IFam.msg x = IFam.msg (π x) := rfl

/-- The action of a permutation on a formula. -/
def IFml.perm (π : FinPerm 𝔸) : IFml 𝔸 → IFml 𝔸
  | .bit c => .bit (π c)
  | .pts c v => .pts (π c) (π • v)
  | .emp => .emp
  | .bot => .bot
  | .tok q k Q => .tok q (π k) (π • Q)
  | .star A B => .star (IFml.perm π A) (IFml.perm π B)

/-- The names of a formula. -/
def IFml.names : IFml 𝔸 → Finset 𝔸
  | .bit c => {c}
  | .pts c v => insert c v.names
  | .emp => ∅
  | .bot => ∅
  | .tok _ k (.lock c) => {k, c}
  | .tok _ k .counter => {k}
  | .tok _ k (.msg x) => {k, x}
  | .star A B => A.names ∪ B.names

end Atomic.CASUse

end RAV

end SSA
