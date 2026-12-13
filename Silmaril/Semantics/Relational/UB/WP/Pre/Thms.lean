module

public import Silmaril.Semantics.Relational.UB.WP.Pre.Defs
public import Silmaril.Semantics.Relational.UB.WP.Thms
public import Silmaril.Semantics.Relational.UB.Bind.Thms
public import Mathlib.Order.GaloisConnection.Basic
import Silmaril.Semantics.Monadic.WP.Pre.Thms
import Silmaril.Proofs.Semantics.Relational.UB.WP.Pre

/-!
# Laws for input preimage weakest preconditions (Catastrophic specialization)

This module is the **Catastrophic specialization** of the generic input-preimage WP API.
The generic API lives in `Silmaril.Semantics.Monadic.WP.Pre.Thms` and applies to any
`[Bind m]` monad. Because `Catastrophic · = WithTop (Set ·)` carries no `Bind` instance
(to avoid conflicts with the `WithTop` Monad instance), the Catastrophic specialization
uses the named `Catastrophic.bind` function throughout.

The laws below are parallel to — and in many cases follow directly from the same algebraic
facts as — the generic laws. Cross-references are given in comments.

## Core laws (order-free)

The three fundamental laws hold by pure monad algebra, with no order on `Catastrophic`:

- **Weakest implication** (`pre_satisfies`): `Pre f Q x → Q (bind x f)`.
- **Composition / substitution** (`pre_comp`): `Pre f (Pre g Q) x ↔ Pre (fun a => bind (f a) g) Q x`
  (associativity of bind).
- **Pure-input reduction** (`pre_pure`): `Pre f Q (pure a) ↔ Q (f a)` (left unit of bind).

## Monotonicity under ordered bind

Monotonicity of `bind · f` in its first argument (from `Bind.Thms.bind_mono`) yields closure:

| Postcondition | Direction | Condition |
|---|---|---|
| `leTarget t` | down-closed | always |
| `notTop` (= `notUB ⊤`) | down-closed | always; `⊤` is the strict maximum |
| `notBottom` (= `notUB ⊥`) | up-closed | always; `⊥` is the strict minimum |
| `geTarget t` | up-closed | always |
| `notUB u` | neither guaranteed | unless `u = ⊤` or `u = ⊥` |

## Complete lattice theory

For `Catastrophic α` as a complete lattice (via `WithTop (Set α)`):

### leTarget: greatest precondition via join-preservation

`bind · f` **preserves sSup** (`bind_first_sSup`): since `Catastrophic α = WithTop (Set α)` and
bind distributes over union of result sets and propagates `⊤` tags, the supremum of a family
bound through `f` equals the bind of the join. This gives the **greatest precondition**:

  `sSup {x | bind x f ≤ t}` satisfies `leTarget f t` and is the largest such precondition.

The GaloisConnection `bind · f ⊣ leTargetGreatest f` (`leTarget_gc`) makes this adjointhood:

  `bind x f ≤ t ↔ x ≤ sSup {x | bind x f ≤ t}`.

### geTarget: least precondition via meet-preservation

`bind · f` does **not** generally preserve `sInf`. The counterexample
(`geTarget_candidate_not_satisfies`) shows that `sInf {x | t ≤ bind x f}` can fail to satisfy
`geTarget f t`. For a constant continuation returning the singleton `{0}` on
`ℕ`, every non-bottom input meets the lower threshold `defined {0}`.
Their infimum is bottom and fails the threshold.

Under the **hypothesis** that `bind · f` preserves `sInf` (e.g. when `f = pure`),
`sInf {x | t ≤ bind x f}` does satisfy `geTarget f t` and is the **least precondition**
(`geTarget_sInf_satisfies_of_meetPreserving`). The hypothesis is stated explicitly; the caller
provides a proof for their specific `f`.

### Monotonicity in threshold

- `leTarget f` is **monotone** in `t`: loosening the upper bound admits more inputs.
- `geTarget f` is **antitone** in `t`: raising the lower bound restricts inputs.
-/

public section

namespace Silmaril.Relational.UB.Catastrophic

variable {α β γ : Type*}

/-! ### Core laws (order-free) -/

@[simp] theorem pre_iff (f : α → Catastrophic β) (Q : Catastrophic β → Prop)
    (x : Catastrophic α) : Pre f Q x ↔ Q (bind x f) := Iff.rfl

/-- Weakest implication: if `x` satisfies postcondition `Q` via `f`, the composed
computation already satisfies `Q`. -/
theorem pre_satisfies {f : α → Catastrophic β} {Q : Catastrophic β → Prop}
    {x : Catastrophic α} (h : Pre f Q x) : Q (bind x f) := h

/-- Monotonicity in the postcondition: a weaker postcondition is easier to achieve. -/
theorem pre_mono {f : α → Catastrophic β} {Q R : Catastrophic β → Prop}
    (hQR : ∀ y, Q y → R y) {x : Catastrophic α} (h : Pre f Q x) : Pre f R x :=
  hQR _ h

/-- **Pure-input reduction**: binding a pure input reduces to applying the continuation. -/
@[simp] theorem pre_pure (f : α → Catastrophic β) (Q : Catastrophic β → Prop) (a : α) :
    Pre f Q (pure a) ↔ Q (f a) := by simp [Pre]

/-- **Composition / substitution**: the preimage through `f` then `g` equals the preimage
through the composed continuation `fun a => bind (f a) g`. Reflects `bind_assoc`. -/
theorem pre_comp (f : α → Catastrophic β) (g : β → Catastrophic γ)
    (Q : Catastrophic γ → Prop) (x : Catastrophic α) :
    Pre f (Pre g Q) x ↔ Pre (fun a => bind (f a) g) Q x := by
  simp [Pre, bind_assoc]

/-! ### Named postcondition unfolding -/

@[simp] theorem notUB_iff (u : Catastrophic β) (f : α → Catastrophic β) (x : Catastrophic α) :
    notUB u f x ↔ bind x f ≠ u := Iff.rfl

@[simp] theorem notTop_iff (f : α → Catastrophic β) (x : Catastrophic α) :
    notTop f x ↔ bind x f ≠ ⊤ := Iff.rfl

@[simp] theorem notBottom_iff (f : α → Catastrophic β) (x : Catastrophic α) :
    notBottom f x ↔ bind x f ≠ ⊥ := Iff.rfl

@[simp] theorem leTarget_iff (f : α → Catastrophic β) (t : Catastrophic β) (x : Catastrophic α) :
    leTarget f t x ↔ bind x f ≤ t := Iff.rfl

@[simp] theorem geTarget_iff (f : α → Catastrophic β) (t : Catastrophic β) (x : Catastrophic α) :
    geTarget f t x ↔ t ≤ bind x f := Iff.rfl

/-- `notTop` is the standard `wp (fun _ => True)` on the composed computation. -/
theorem notTop_iff_wp_true (f : α → Catastrophic β) (x : Catastrophic α) :
    notTop f x ↔ wp (fun _ => True) (bind x f) := by
  rw [wp_true_iff]; rfl

/-- `notTop` and `notUB ⊤` are definitionally equal. -/
theorem notTop_eq_notUB_top (f : α → Catastrophic β) :
    @notTop α β f = notUB ⊤ f := rfl

/-- `notBottom` and `notUB ⊥` are definitionally equal. -/
theorem notBottom_eq_notUB_bot (f : α → Catastrophic β) :
    @notBottom α β f = notUB ⊥ f := rfl

/-! ### Monotonicity under ordered bind -/

/-- `leTarget` is **down-closed**: a smaller input achieves the same upper-bound postcondition.
Proof: `x ≤ y` gives `bind x f ≤ bind y f` by `bind_mono`, then transitivity with `bind y f ≤ t`. -/
theorem leTarget_of_le {f : α → Catastrophic β} {t : Catastrophic β}
    {x y : Catastrophic α} (hxy : x ≤ y) (hy : leTarget f t y) : leTarget f t x :=
  (bind_mono hxy (fun _ => le_rfl)).trans hy

/-- `notTop` is **down-closed**: an input below a safe one is safe.
Proof: `x ≤ y` and `bind y f ≠ ⊤` imply `bind x f ≤ bind y f < ⊤`, so `bind x f ≠ ⊤`. -/
theorem notTop_of_le {f : α → Catastrophic β} {x y : Catastrophic α}
    (hxy : x ≤ y) (hy : notTop f y) : notTop f x :=
  fun h => hy (top_unique (h ▸ bind_mono hxy (fun _ => le_rfl)))

/-- `notBottom` is **up-closed**: a larger input still avoids the empty defined output.
Proof: `x ≤ y` and `bind x f ≠ ⊥` give `⊥ < bind x f ≤ bind y f`, so `bind y f ≠ ⊥`. -/
theorem notBottom_of_le {f : α → Catastrophic β} {x y : Catastrophic α}
    (hxy : x ≤ y) (hx : notBottom f x) : notBottom f y :=
  fun h => hx (le_antisymm (h ▸ bind_mono hxy (fun _ => le_rfl)) bot_le)

/-- `geTarget` is **up-closed**: an input above a threshold-satisfying one still satisfies it.
Proof: `t ≤ bind x f ≤ bind y f`. -/
theorem geTarget_of_le {f : α → Catastrophic β} {t : Catastrophic β} {x y : Catastrophic α}
    (hxy : x ≤ y) (hx : geTarget f t x) : geTarget f t y :=
  hx.trans (bind_mono hxy (fun _ => le_rfl))

/-- `notUB u` is down-closed when `u = ⊤`. Equivalent to `notTop_of_le`. -/
theorem notUB_top_of_le {f : α → Catastrophic β} {x y : Catastrophic α}
    (hxy : x ≤ y) (hy : notUB ⊤ f y) : notUB ⊤ f x := notTop_of_le hxy hy

/-- `notUB u` is up-closed when `u = ⊥`. Equivalent to `notBottom_of_le`. -/
theorem notUB_bot_of_le {f : α → Catastrophic β} {x y : Catastrophic α}
    (hxy : x ≤ y) (hx : notUB ⊥ f x) : notUB ⊥ f y := notBottom_of_le hxy hx

/-! ### Monotonicity in threshold -/

/-- `leTarget` is **monotone** in the threshold: loosening the upper bound admits more inputs. -/
theorem leTarget_mono_threshold {f : α → Catastrophic β} {t t' : Catastrophic β}
    (htt : t ≤ t') {x : Catastrophic α} (hx : leTarget f t x) : leTarget f t' x :=
  hx.trans htt

/-- `geTarget` is **antitone** in the threshold: raising the lower bound restricts inputs. -/
theorem geTarget_antitone_threshold {f : α → Catastrophic β} {t t' : Catastrophic β}
    (htt : t ≤ t') {x : Catastrophic α} (hx : geTarget f t' x) : geTarget f t x :=
  htt.trans hx

/-! ### Complete lattice: greatest precondition for leTarget -/

/-- **Join-preservation**: `bind · f` distributes over arbitrary suprema.
For `Catastrophic α = WithTop (Set α)`, bind union of result sets through `f` equals
the union of bound sets. The key cases are propagation of `⊤` tags and union distributivity. -/
theorem bind_first_sSup (S : Set (Catastrophic α)) (f : α → Catastrophic β) :
    bind (sSup S) f = sSup (S.image (bind · f)) :=
  Proofs.Relational.UB.Catastrophic.Pre.bind_first_sSup S f

/-- The **candidate greatest precondition** for `leTarget f t` is `sSup {x | bind x f ≤ t}`.
Under join-preservation (which holds unconditionally for `Catastrophic`), this candidate
**satisfies** `leTarget f t`, making it the greatest precondition. -/
noncomputable def leTargetGreatest (f : α → Catastrophic β) (t : Catastrophic β) : Catastrophic α :=
  sSup {x | bind x f ≤ t}

/-- The candidate greatest precondition satisfies the postcondition. -/
theorem leTargetGreatest_satisfies (f : α → Catastrophic β) (t : Catastrophic β) :
    leTarget f t (leTargetGreatest f t) :=
  Proofs.Relational.UB.Catastrophic.Pre.leTarget_gc f |>.l_u_le t

/-- **Greatest precondition / adjointhood**: `x` satisfies `leTarget f t` iff `x` is below the
greatest precondition. This is the GaloisConnection `bind · f ⊣ leTargetGreatest f`. -/
theorem leTarget_greatest_iff (f : α → Catastrophic β) (t : Catastrophic β)
    (x : Catastrophic α) :
    leTarget f t x ↔ x ≤ leTargetGreatest f t :=
  Proofs.Relational.UB.Catastrophic.Pre.leTarget_gc f x t

/-- The GaloisConnection `bind · f ⊣ leTargetGreatest f` as a single record. -/
theorem leTarget_gc (f : α → Catastrophic β) :
    GaloisConnection (fun x : Catastrophic α => bind x f) (leTargetGreatest f) :=
  Proofs.Relational.UB.Catastrophic.Pre.leTarget_gc f

/-- The largest defined output admits every ordinary result and excludes UB. -/
theorem notTop_iff_leTarget_defined_univ (f : α → Catastrophic β) (x : Catastrophic α) :
    notTop f x ↔ leTarget f (defined Set.univ) x := by
  rw [notTop_iff, leTarget_iff]
  cases bind x f using WithTop.recTopCoe <;> simp [defined]

/-- There is a greatest UB-free input even when some continuations reach UB. -/
theorem notTop_greatest_iff (f : α → Catastrophic β) (x : Catastrophic α) :
    notTop f x ↔ x ≤ leTargetGreatest f (defined Set.univ) :=
  (notTop_iff_leTarget_defined_univ f x).trans (leTarget_greatest_iff f _ x)

/-- Even for the identity continuation the non-bottom inputs need not have a least one. -/
theorem notBottom_pure_no_least :
    ¬ ∃ x : Catastrophic ℕ, notBottom pure x ∧ ∀ y, notBottom pure y → x ≤ y :=
  Proofs.Relational.UB.Catastrophic.Pre.notBottom_pure_no_least

/-! ### Complete lattice: least precondition for geTarget -/

/-- **Non-attainment example**: the candidate `geTargetCandidate f t` need not satisfy
`geTarget f t`. Monotonicity of `bind · f` alone does not suffice.

Witness: `f : ℕ → Catastrophic ℕ` defined as the constant `fun _ => defined {0}`, and
`t = defined {0}`. The satisfying set `{x | defined {0} ≤ bind x f}` equals
`{x : Catastrophic ℕ | x ≠ ⊥}` (all non-bottom inputs, since `bind x f = ⊥ ↔ x = ⊥`).
Its infimum is `⊥`: the forget-set of `sInf S` is a subset of every singleton `{n}` (for
`n : ℕ`, since `defined {n} ∈ S`), hence empty, forcing `sInf S = defined ∅ = ⊥`. But
`bind ⊥ f = ⊥` and `defined {0} ⊄ defined ∅`, so the candidate fails. -/
theorem geTarget_candidate_not_satisfies :
    ∃ (f : ℕ → Catastrophic ℕ) (t : Catastrophic ℕ),
      ¬ geTarget f t (geTargetCandidate f t) :=
  Proofs.Relational.UB.Catastrophic.Pre.geTarget_candidate_not_satisfies

/-- Under **meet-preservation** (a hypothesis on `f`), the candidate least precondition
satisfies `geTarget f t`, making it the genuine least precondition. -/
theorem geTarget_sInf_satisfies_of_meetPreserving
    {f : α → Catastrophic β}
    (hf : ∀ (S : Set (Catastrophic α)), bind (sInf S) f = sInf (S.image (bind · f)))
    (t : Catastrophic β) : geTarget f t (geTargetCandidate f t) :=
  Proofs.Relational.UB.Catastrophic.Pre.geTarget_sInf_of_meetPreserving f hf t

/-- Under meet-preservation, the least precondition / adjointhood: `t ≤ bind x f` iff
`geTargetCandidate f t ≤ x`. -/
theorem geTarget_least_iff_of_meetPreserving
    {f : α → Catastrophic β}
    (hf : ∀ (S : Set (Catastrophic α)), bind (sInf S) f = sInf (S.image (bind · f)))
    (t : Catastrophic β) (x : Catastrophic α) :
    geTarget f t x ↔ geTargetCandidate f t ≤ x :=
  ⟨fun h => sInf_le h, fun hle =>
    (geTarget_sInf_satisfies_of_meetPreserving hf t).trans (bind_mono hle (fun _ => le_rfl))⟩

/-- **Justification for join-preservation**: `bind · f` always preserves sSup for `Catastrophic`.
This is why the greatest precondition always exists for `leTarget`. By contrast, meet-preservation
fails in general (see `geTarget_candidate_not_satisfies`). -/
theorem leTarget_join_preservation_holds (f : α → Catastrophic β) :
    ∀ (S : Set (Catastrophic α)), bind (sSup S) f = sSup (S.image (bind · f)) :=
  fun S => bind_first_sSup S f

/-! ### Note on emptiness

The satisfying sets for `leTarget f t` and `geTarget f t` on `Catastrophic` are **never
empty**: the absorption laws `bind ⊥ f = ⊥ ≤ t` and `bind ⊤ f = ⊤ ≥ t` guarantee that
`⊥ ∈ {x | bind x f ≤ t}` and `⊤ ∈ {x | t ≤ bind x f}` for all `f` and `t`.
Consequently, the emptiness lemmas of the generic API
(`Silmaril.Semantics.Monadic.WP.Pre.Thms.leTargetGreatest_eq_bot_of_empty` and
`geTargetCandidate_eq_top_of_empty`) are vacuously true here and are not restated.

For the generic API and for monads where the satisfying sets can be empty, see
`Silmaril.Semantics.Monadic.WP.Pre.Thms`. -/

end Silmaril.Relational.UB.Catastrophic
