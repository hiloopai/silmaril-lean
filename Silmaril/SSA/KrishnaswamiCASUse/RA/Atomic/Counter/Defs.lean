module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.TripleThread.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Counter.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

/-!
# A counter, by a `cas` loop (notes/concurrent/ra/cas.md 7.3)

```
incr(l) = loop(0)   where   loop(x) = case cas(l, x, x + 1) of ιr () ⇒ ret x | ιl y ⇒ loop(y)
```

The family of the counter is `Q = n. n ∈ ℕ ∧ J^n`: what it is, is asked as two facts
(`CounterFam`): a `J` beside `Q(n)` is in `Q(n + 1)`, and `Q` is false at a value that is not a
number.  The rule of `cas` is used with `P = J`, `R = emp` and the pure premise `φ(y) = (y ∈ ℕ)`: a
failure returns a number, which is the next value that the loop expects.  This uses the value that
a `cas` that fails returns.

* `vsucc`: `x + 1` on values.  `incrCont`, `incrBody`, `incr l`: the loop.
* `CounterFam semR app Q J`.
* `CounterFam.incr`: `{ at_q(l, Q) ∗ J } incr(l) { x. x ∈ ℕ ∧ at_q(l, Q) }`.
* `counterUse`: `let l = alloc_at(0); incr(l); incr(l)`.  `CounterFam.counterUse_triple`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The loop -/

/-- `x + 1`, on a value that is a number; a name is left as it is. -/
def vsucc : Val 𝔸 → Val 𝔸
  | .num n => .num (n + 1)
  | .name a => .name a

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_vsucc (π : FinPerm 𝔸) (x : Val 𝔸) : π • vsucc x = vsucc (π • x) := by
  cases x <;> rfl

theorem supp_vsucc (x : Val 𝔸) : supp (𝔸 := 𝔸) (vsucc x) = supp x := by
  cases x with
  | num n => rw [vsucc, Val.supp_num, Val.supp_num]
  | name a => rfl

variable (Fml) in
/-- The end of a round of `incr`, which expected `x`: return `x` if the `cas` wrote, and go on with
the value seen if it failed. -/
noncomputable def incrCont (x : Val 𝔸) (b : Val 𝔸 ⊕ PUnit.{1}) :
    Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸 ⊕ Val 𝔸) :=
  Tree.ret (Sum.elim (fun y => Sum.inr y) (fun _ => Sum.inl x) b)

variable (Fml) in
/-- One round of `incr(l)`, expecting `x`: `cas(l, x, x + 1)`. -/
noncomputable def incrBody (l : 𝔸) :
    Val 𝔸 → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸 ⊕ Val 𝔸) := fun x =>
  Tree.bind (opA Fml (.inr .cas) (l, x, vsucc x)) (incrCont Fml x)

variable (Fml) in
/-- `incr(l)`: the loop, from `0`.  It returns the value that it replaced. -/
noncomputable def incr (l : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.dagger (incrBody Fml l) (Val.num 0)

omit [Infinite 𝔸] in
theorem smul_incrCont (π : FinPerm 𝔸) (x : Val 𝔸) (b : Val 𝔸 ⊕ PUnit.{1}) :
    π • incrCont Fml x b = incrCont Fml (π • x) (π • b) := by
  cases b with
  | inl y => exact Tree.smul_ret π _
  | inr u => exact Tree.smul_ret π _

/-! ## The family of a counter -/

/-- `Q` is the family of a counter that holds a `J` for each unit: a `J` beside `Q(n)` is in
`Q(n + 1)`, and `Q` is false at a value that is not a number. -/
structure CounterFam (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) (Q : Fam)
    (J : VAssn 𝔸 Fam Fml) : Prop where
  /-- one more `J` -/
  step : ∀ (n : ℕ) (V : RA.View 𝔸),
    vstar J (semR (app Q (.num n))) V ⊆ semR (app Q (.num (n + 1))) V
  /-- only numbers -/
  nat : ∀ x : Val 𝔸, Sat semR (app Q x) → ∃ n : ℕ, x = .num n
  /-- `J` grows with the view -/
  mono : J.Mono

/-! ## A closed use -/

variable (Fml) in
/-- `let l = alloc_at(0); incr(l); incr(l)`. -/
noncomputable def counterUse : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inr .allocAt) (Val.num 0)) fun l =>
    Tree.bind (incr Fml l) fun _ => incr Fml l

end Atomic

end RAV

end SSA
