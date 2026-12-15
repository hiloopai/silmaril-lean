module

public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Thr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: formulas, and the model of threads (notes/concurrent/syntax.md 1.6)

The formulas of handles and locks are syntax.  This is a small syntax, with what a lock or a
handle of the examples holds.

* `Std.Body 𝔸`: the closed formulas without their level.  `emp`, `l ↦ v`, `l ↦ −`, `φ ∗ ψ`, a cell of a
  lock `lock_q(ℓ, (R, n))` that is not held, and a handle `handle(a, (Q, n))`.  So a formula may have
  a cell of a lock or a handle, whose formula is again a formula with a level.
* `Std.Fml 𝔸`: a closed formula, a body and a level (syntax.md 1.6: "take the formula to be a pair
  `(R, n)`").  Both are nominal sets.
* `Std.Body.sem`, `Std.Fml.sem`: the meaning, a set of parts.  `sem_smul`: it is equivariant.
* `Std.precise`: every formula is precise.  `Std.noHeld`: no formula has a held cell.
* `Std.thr`: the `Ref.ThrModel` of the standard model.  `Tid` and `Lock` are the base types of that
  name; an id and a lock are names.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

/-- The closed formulas, without their level. -/
inductive Body (𝔸 : Type) : Type
  /-- `emp` -/
  | emp : Body 𝔸
  /-- `l ↦ v` -/
  | pt (l : 𝔸) (v : Val 𝔸) : Body 𝔸
  /-- `l ↦ −` -/
  | ptAny (l : 𝔸) : Body 𝔸
  /-- `φ ∗ ψ` -/
  | star (φ ψ : Body 𝔸) : Body 𝔸
  /-- `lock_q(ℓ, (R, n))`: a cell of the lock `ℓ`, not held -/
  | lock (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (ℓ : 𝔸) (R : Body 𝔸) (n : ℕ) : Body 𝔸
  /-- `handle(a, (Q, n))` -/
  | hdl (a : 𝔸) (Q : Body 𝔸) (n : ℕ) : Body 𝔸

/-- A closed formula: a body and a level. -/
@[ext] structure Fml (𝔸 : Type) : Type where
  /-- the formula -/
  body : Body 𝔸
  /-- its level -/
  lv : ℕ

variable {𝔸 : Type}

namespace Body

/-- The action of a permutation. -/
def smul (π : FinPerm 𝔸) : Body 𝔸 → Body 𝔸
  | .emp => .emp
  | .pt l v => .pt (π l) (π • v)
  | .ptAny l => .ptAny (π l)
  | .star φ ψ => .star (φ.smul π) (ψ.smul π)
  | .lock q hq hq' ℓ R n => .lock q hq hq' (π ℓ) (R.smul π) n
  | .hdl a Q n => .hdl (π a) (Q.smul π) n

instance : SMul (FinPerm 𝔸) (Body 𝔸) := ⟨smul⟩

@[simp] theorem smul_emp (π : FinPerm 𝔸) : π • (Body.emp : Body 𝔸) = .emp := rfl

@[simp] theorem smul_pt (π : FinPerm 𝔸) (l : 𝔸) (v : Val 𝔸) :
    π • Body.pt l v = .pt (π l) (π • v) := rfl

@[simp] theorem smul_ptAny (π : FinPerm 𝔸) (l : 𝔸) : π • Body.ptAny l = .ptAny (π l) := rfl

@[simp] theorem smul_star (π : FinPerm 𝔸) (φ ψ : Body 𝔸) :
    π • Body.star φ ψ = .star (π • φ) (π • ψ) := rfl

@[simp] theorem smul_lock (π : FinPerm 𝔸) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (ℓ : 𝔸)
    (R : Body 𝔸) (n : ℕ) : π • Body.lock q hq hq' ℓ R n = .lock q hq hq' (π ℓ) (π • R) n := rfl

@[simp] theorem smul_hdl (π : FinPerm 𝔸) (a : 𝔸) (Q : Body 𝔸) (n : ℕ) :
    π • Body.hdl a Q n = .hdl (π a) (π • Q) n := rfl

variable [DecidableEq 𝔸]

/-- The names of a formula. -/
def names : Body 𝔸 → Finset 𝔸
  | .emp => ∅
  | .pt l v => insert l v.names
  | .ptAny l => {l}
  | .star φ ψ => φ.names ∪ ψ.names
  | .lock _ _ _ ℓ R _ => insert ℓ R.names
  | .hdl a Q _ => insert a Q.names

end Body

end Std

end SSA
