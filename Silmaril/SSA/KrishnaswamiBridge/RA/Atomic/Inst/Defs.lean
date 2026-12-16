module

public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Inst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.Counting

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The families and the formulas -/

/-- The families of the instance. -/
inductive IFam (𝔸 : Type) : Type
  /-- the family of a lock that protects the bit at `c` -/
  | lock (c : 𝔸)
  /-- the family of a counter: a number, with nothing -/
  | counter
  /-- the family of a counter that holds the cell `c ↦ 0` for its one unit -/
  | count (c : 𝔸)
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
  | .count c => .count (π c)
  | .msg x => .msg (π x)

omit [Infinite 𝔸] in
instance : Nominal 𝔸 (IFam 𝔸) where
  smul := IFam.perm
  one_smul Q := by cases Q <;> rfl
  mul_smul π σ Q := by cases Q <;> rfl
  exists_supports Q := by
    cases Q with
    | lock c => exact ⟨{c}, fun π hπ => congrArg IFam.lock (hπ c (by simp))⟩
    | counter => exact ⟨∅, fun _ _ => rfl⟩
    | count c => exact ⟨{c}, fun π hπ => congrArg IFam.count (hπ c (by simp))⟩
    | msg x => exact ⟨{x}, fun π hπ => congrArg IFam.msg (hπ x (by simp))⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem IFam.smul_lock (π : FinPerm 𝔸) (c : 𝔸) : π • IFam.lock c = IFam.lock (π c) := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem IFam.smul_counter (π : FinPerm 𝔸) : π • (IFam.counter : IFam 𝔸) = IFam.counter :=
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
@[simp] theorem IFam.smul_count (π : FinPerm 𝔸) (c : 𝔸) : π • IFam.count c = IFam.count (π c) :=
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
  | .tok _ k (.count c) => {k, c}
  | .tok _ k (.msg x) => {k, x}
  | .star A B => A.names ∪ B.names

end Atomic.Counting

end RAV

end SSA
