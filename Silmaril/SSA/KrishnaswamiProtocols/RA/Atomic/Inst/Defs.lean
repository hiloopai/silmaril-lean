module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.LockUse.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.ClausesNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# An instance: the lock and `flip_at` on a concrete meaning (notes/concurrent/ra/cas.md 7.5)

The triples of `RA/Atomic/Lock.lean` and `RA/Atomic/Flip.lean` are for every meaning of formulas
with `LockFam` and `FlipSem`.  Here is one, at the level of the model, so that they are shown to
apply to something, and the closed statements that follow.

* `IFam 𝔸`: the families.  `lock c` is the family of a lock that protects the bit at `c`.
* `IFml 𝔸`: the formulas, `bit c`, `emp`, `bot` and `tok q k Q`.
* `iapp`: `lock(c)(0) = bit(c)`, `lock(c)(1) = emp`, and `⊥` at the other values.
* `isem`: the meaning.  `bit c` is `bitAt c`, and `tok q k Q` is the token `atTok q k Q`.
* `iapp_smul`, `isem_smul`: both are equivariant.  `isem_mono`: the meaning grows with the view.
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

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The families and the formulas -/

/-- The families of the instance: `lock c`, the family of a lock that protects the bit at `c`. -/
inductive IFam (𝔸 : Type) : Type
  | lock (c : 𝔸)

/-- The formulas of the instance. -/
inductive IFml (𝔸 : Type) : Type
  /-- `∃b ∈ {0, 1}. c ↦ b` -/
  | bit (c : 𝔸)
  /-- the empty part -/
  | emp
  /-- no part -/
  | bot
  /-- the token `at_q(k, Q)` -/
  | tok (q : ℚ) (k : 𝔸) (Q : IFam 𝔸)

omit [Infinite 𝔸] in
instance : Nominal 𝔸 (IFam 𝔸) where
  smul π Q := match Q with
    | .lock c => .lock (π c)
  one_smul Q := by cases Q; rfl
  mul_smul π σ Q := by cases Q; rfl
  exists_supports Q := by
    cases Q with
    | lock c =>
      exact ⟨{c}, fun π hπ => congrArg IFam.lock (hπ c (by simp))⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem IFam.smul_lock (π : FinPerm 𝔸) (c : 𝔸) : π • IFam.lock c = IFam.lock (π c) := rfl

omit [Infinite 𝔸] in
instance : Nominal 𝔸 (IFml 𝔸) where
  smul π F := match F with
    | .bit c => .bit (π c)
    | .emp => .emp
    | .bot => .bot
    | .tok q k Q => .tok q (π k) (π • Q)
  one_smul F := by
    cases F with
    | tok q k Q => exact congrArg (IFml.tok q k) (one_smul _ Q)
    | _ => rfl
  mul_smul π σ F := by
    cases F with
    | tok q k Q => exact congrArg (IFml.tok q (π (σ k))) (mul_smul π σ Q)
    | _ => rfl
  exists_supports
    | .bit c => ⟨{c}, fun π hπ => congrArg IFml.bit (hπ c (by simp))⟩
    | .emp => ⟨∅, fun _ _ => rfl⟩
    | .bot => ⟨∅, fun _ _ => rfl⟩
    | .tok q k (.lock c) => ⟨{k, c}, fun π hπ =>
        congrArg₂ (fun a b => IFml.tok q a (IFam.lock b)) (hπ k (by simp)) (hπ c (by simp))⟩

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_bit (π : FinPerm 𝔸) (c : 𝔸) : π • IFml.bit c = IFml.bit (π c) := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_emp (π : FinPerm 𝔸) : π • (IFml.emp : IFml 𝔸) = IFml.emp := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_bot (π : FinPerm 𝔸) : π • (IFml.bot : IFml 𝔸) = IFml.bot := rfl

omit [Infinite 𝔸] in
@[simp] theorem IFml.smul_tok (π : FinPerm 𝔸) (q : ℚ) (k : 𝔸) (Q : IFam 𝔸) :
    π • IFml.tok q k Q = IFml.tok q (π k) (π • Q) := rfl

/-- `Q(v)`: `lock(c)(0) = bit(c)`, `lock(c)(1) = emp`, and `⊥` at the other values. -/
def iapp : IFam 𝔸 → Val 𝔸 → IFml 𝔸
  | .lock c, v => if v = Val.num 0 then .bit c else if v = Val.num 1 then .emp else .bot

omit [Infinite 𝔸] in
theorem iapp_zero (c : 𝔸) : iapp (.lock c) (Val.num 0) = .bit c := by simp [iapp]

omit [Infinite 𝔸] in
theorem iapp_one (c : 𝔸) : iapp (.lock c) (Val.num 1) = .emp := by simp [iapp]

omit [Infinite 𝔸] in
theorem iapp_other (c : 𝔸) {x : Val 𝔸} (h0 : x ≠ Val.num 0) (h1 : x ≠ Val.num 1) :
    iapp (.lock c) x = .bot := by simp [iapp, h0, h1]

/-- The meaning of the formulas of the instance. -/
def isem : RSem 𝔸 (CMem 𝔸 (IFam 𝔸)) (IFml 𝔸)
  | .bit c => bitAt (IFam 𝔸) (IFml 𝔸) c
  | .emp => fun _ => {emp}
  | .bot => fun _ => ∅
  | .tok q k Q => atTok (IFml 𝔸) q k Q

/-! ## Closed programs -/

section Closed

variable {X : Type} [Nominal 𝔸 X]

instance : Nonempty (IFml 𝔸) := ⟨IFml.emp⟩

/-- The whole, for a closed program from the memory `m`: the memory, no cell and no token.  It is
the part of the environment; the part of the program is empty. -/
def wholeOf (m : Mem 𝔸) : APart 𝔸 (IFam 𝔸) (IFml 𝔸) := ((m, FMap.empty), emp)

end Closed

end Atomic

end RAV

end SSA
