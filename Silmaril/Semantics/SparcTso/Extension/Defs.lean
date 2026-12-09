module

public import Silmaril.Semantics.SparcTso.Axioms.Defs
public import Silmaril.Semantics.StrictOrderExtension.Defs

/-!
# SPARC TSO: extending TSO-consistent orders (Prop. 2.4, Cor. 2.5)

Kavanagh and Brookes, *A Denotational Semantics for SPARC TSO* (arXiv:1711.00931v4),
§2.2. Prop. 2.4 reads, in the v4 TeX source:

> Let `<_T` be TSO-consistent for `P` and `a, b ∈ P` be two actions such that
> `a ∥_T b`. Let `<_ab` be the transitive closure of `<_T ∪ {(a,b)}`. If there exist
> maximum writes under `a` and `b` relative to `≤_T`, call them `μ_a` and `μ_b`,
> respectively. If either `μ_a` and `μ_b` exist and `μ_a <_T μ_b`, or `μ_a` does not
> exist, then `<_ab` is TSO-consistent for `P`.

Cor. 2.5: if `P` is a finite program order and `<_T` is TSO-consistent with `P`, some
total order `⊏_T ⊇ <_T` is TSO-consistent with `P`.

* `extend P T a b` is `<_ab`, the closed form of the transitive closure
  (`StrictOrderExtension.addPair`).
* `IsMaxWriteBelow P T a m`: `m` is the paper's `μ_a`, the `≤_T`-maximum global write
  in `⌊a⌋_T`. Axiom O totally orders writes, so maximal and maximum coincide.
* `Prop24Hyp P T a b` is the paper's hypothesis, read literally: "`μ_a` does not exist"
  covers both "no write lies under `a`" and, for infinite `P`, "the writes under `a`
  have no maximum".
* `Prop24HypLe P T a b` is the corrected hypothesis: `μ_a ≤_T μ_b`, or no write lies
  under `a`.
* `WritesBelowBefore P T a b`, every write weakly below `a` is strictly below `b`, is
  the condition the proof actually uses. Both hypotheses above imply it (the literal
  one only when the writes under `a` are finitely many).

The examples `Prop24Infinite`, `Prop24Strict` and `Prop24Gap` are the checked witnesses for the
corrections; see `Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe u v w

open Pomset

variable {Loc : Type v} {Val : Type w}

section Extension

variable (P : Pomset.{u} (Act Loc Val)) (T : P.E → P.E → Prop)

/-- `<_ab`: the transitive closure of `<_T ∪ {(a, b)}`, in closed form. -/
abbrev extend (a b : P.E) : P.E → P.E → Prop := StrictOrderExtension.addPair T a b

/-- `m` is the maximum global write under `a` relative to `≤_T` (the paper's `μ_a`). -/
def IsMaxWriteBelow (a m : P.E) : Prop :=
  (P.label m).IsWrite ∧ TLe P T m a ∧
    ∀ w, (P.label w).IsWrite → TLe P T w a → TLe P T w m

/-- Prop. 2.4's hypothesis, read literally: `μ_a` and `μ_b` exist with `μ_a <_T μ_b`,
or `μ_a` does not exist. -/
def Prop24Hyp (a b : P.E) : Prop :=
  (∃ ma mb, IsMaxWriteBelow P T a ma ∧ IsMaxWriteBelow P T b mb ∧ T ma mb) ∨
    ¬ ∃ ma, IsMaxWriteBelow P T a ma

/-- The corrected hypothesis: `μ_a` and `μ_b` exist with `μ_a ≤_T μ_b`, or no global
write lies under `a`. -/
def Prop24HypLe (a b : P.E) : Prop :=
  (∃ ma mb, IsMaxWriteBelow P T a ma ∧ IsMaxWriteBelow P T b mb ∧ TLe P T ma mb) ∨
    ∀ w, (P.label w).IsWrite → ¬ TLe P T w a

/-- Every global write weakly below `a` is strictly below `b` (under `<_T`). -/
def WritesBelowBefore (a b : P.E) : Prop :=
  ∀ w, (P.label w).IsWrite → TLe P T w a → T w b

/-- `a ∥_T b`: incomparable under `≤_T`. -/
def TIncomparable (a b : P.E) : Prop := ¬ TLe P T a b ∧ ¬ TLe P T b a

end Extension

/-! ## Witness: the literal hypothesis fails for infinite program orders -/

namespace Prop24Infinite

/-- Events: writes `w n` (each `x := 0`), skips `a` and `b`, and the read `r : x = 0`. -/
inductive Ev where
  | w (n : ℕ)
  | a
  | b
  | r
  deriving DecidableEq

/-- The candidate order: `w 0 < w 1 < ⋯ < a` and `b < r`. -/
def tlt : Ev → Ev → Prop
  | .w i, .w j => i < j
  | .w _, .a => True
  | .b, .r => True
  | _, _ => False

/-- The discrete program order on `Ev`: no two events are ordered. -/
abbrev pomset : Pomset.{0} (Act Unit ℕ) where
  E := Ev
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans h _ := h
  label
    | .w _ => .write () 0
    | .a => .skip
    | .b => .skip
    | .r => .read () 0

/-- The initial state `x ↦ 0`. -/
def σ : Unit → Option ℕ := fun _ => some 0

end Prop24Infinite

/-! ## Witness: "under `a`" must include `a` itself -/

namespace Prop24Strict

/-- Events `0 : x := 1` and `1 : x = 0`, unordered. Read with "strictly below", no
write lies under the write `0`, yet adding `0 < 1` breaks axiom V. The paper's
"relative to `≤_T`" rules this reading out; `IsMaxWriteBelow` uses `≤_T`. -/
abbrev pomset : Pomset.{0} (Act Unit ℕ) where
  E := Fin 2
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans h _ := h
  label := ![.write () 1, .read () 0]

end Prop24Strict

/-! ## Witness: the strict hypothesis cannot orient a fork -/

namespace Prop24Gap

/-- Events `0 : x := 1`, `1 : δ`, `2 : δ`, with `0 < 1` and `0 < 2`: a fork after a write.
Axiom F forces `<_T` to contain the program order, and `<_T := <_P` is TSO-consistent. -/
abbrev pomset : Pomset.{0} (Act Unit ℕ) where
  E := Fin 3
  lt a b := a.val = 0 ∧ b.val ≠ 0
  lt_irrefl a := by omega
  lt_trans := by omega
  label := ![.write () 1, .skip, .skip]

end Prop24Gap

end Silmaril.Semantics.SparcTso
