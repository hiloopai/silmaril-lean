module

public import Silmaril.Semantics.Monadic.WP.Pre.Defs
public import Mathlib.Order.GaloisConnection.Basic
public import Silmaril.Prelude.UB.Thms

/-!
# Generic laws for the input preimage WP

## Core laws

The following hold for any `[Bind m]` and are purely definitional:

- `pre_iff` / `pre_satisfies`: unfolding
- `pre_mono`: weakening the postcondition

With `[LawfulMonad m]` (which provides `pure_bind` and `bind_assoc`):

- `pre_pure`: `Pre f Q (pure a) ↔ Q (f a)` — left unit
- `pre_comp`: `Pre f (Pre g Q) x ↔ Pre (fun a => f a >>= g) Q x` — Kleisli composition

## Closure under monotone bind

Each closure property takes a plain hypothesis
  `hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f`
rather than a named typeclass, to avoid a hard dependency on the ordered-monad
class hierarchy (which is developed independently in `Semantics.Bind`).

| Postcondition | Direction | Needed order |
|---|---|---|
| `leTarget t` | down-closed | `[Preorder (m β)]` |
| `notTop` | down-closed | `[OrderTop (m β)]` |
| `notBottom` | up-closed | `[OrderBot (m β)]` |
| `geTarget t` | up-closed | `[Preorder (m β)]` |
| `notUB ub` | neither | — unless `ub = ⊤` or `ub = ⊥` |

## Complete-lattice preconditions (generic)

For `[CompleteLattice (m α)]` and `[CompleteLattice (m β)]`, under hypotheses:

- **Join-preservation**: `hsSup : ∀ S, sSup S >>= f = sSup (S.image (· >>= f))`
  — gives the **greatest precondition** `sSup {x | x >>= f ≤ t}` for `leTarget f t`
  and a GaloisConnection `(· >>= f) ⊣ leTargetGreatest f`.

- **Meet-preservation**: `hsInf : ∀ S, sInf S >>= f = sInf (S.image (· >>= f))`
  — gives the **least precondition** `sInf {x | t ≤ x >>= f}` for `geTarget f t`
  and a GaloisConnection `geTargetCandidate f ⊣ (· >>= f)`.

The Catastrophic API proves arbitrary join preservation and gives a counterexample
to unconditional attainment of the infimum.

## Emptiness

When the satisfying set is empty, the candidates degenerate to `⊥` or `⊤`:

- `leTargetGreatest_eq_bot_of_empty`: no input achieves `leTarget f t` ⟹ candidate = `⊥`
- `geTargetCandidate_eq_top_of_empty`: no input achieves `geTarget f t` ⟹ candidate = `⊤`

These are non-vacuous at the generic level. For `Catastrophic`, the absorption laws
`bind ⊥ f = ⊥ ≤ t` and `bind ⊤ f = ⊤ ≥ t` guarantee the satisfying sets are never
empty, so these lemmas are omitted from the Catastrophic specialization.
-/

universe u v

public section

namespace Silmaril.Semantics.Monadic.WP

variable {m : Type u → Type v} {α β γ : Type u}

section
variable [Bind m]

/-! ### Core laws (order-free) -/

@[simp] theorem pre_iff (f : α → m β) (Q : m β → Prop) (x : m α) :
    Pre f Q x ↔ Q (x >>= f) := Iff.rfl

/-- Weakest implication: if `x` satisfies postcondition `Q` via `f`,
the composed computation satisfies `Q`. -/
theorem pre_satisfies {f : α → m β} {Q : m β → Prop} {x : m α} (h : Pre f Q x) :
    Q (x >>= f) := h

/-- Monotonicity in the postcondition: a weaker postcondition is easier to achieve. -/
theorem pre_mono {f : α → m β} {Q R : m β → Prop} (hQR : ∀ y, Q y → R y) {x : m α}
    (h : Pre f Q x) : Pre f R x :=
  hQR _ h

/-- Every sufficient input predicate implies the preimage. -/
theorem pre_weakest (f : α → m β) (Q : m β → Prop) (P : m α → Prop) :
    (∀ x, P x → Q (x >>= f)) ↔ (∀ x, P x → Pre f Q x) := Iff.rfl

/-- Excluding one UB value characterizes safety when every recognized UB equals it. -/
theorem pre_noUB_iff [RecognizesUB (m β)] [HasUB (m β)] (hu : UniqueUB (m β))
    (f : α → m β) (x : m α) :
    Pre f NoUB x ↔ notUB HasUB.ub f x :=
  ⟨fun h he => h (he.symm ▸ HasUB.ub_isUB),
   fun h hu' => h (hu _ _ hu' HasUB.ub_isUB)⟩

end

section
variable [Monad m]

/-- **Pure-input reduction**: binding a pure input reduces to applying the continuation. -/
@[simp] theorem pre_pure [LawfulMonad m] (f : α → m β) (Q : m β → Prop) (a : α) :
    Pre f Q (pure a) ↔ Q (f a) := by simp [Pre]

/-- **Kleisli composition**: the preimage through `f` then `g` equals the preimage through the
composed continuation `fun a => f a >>= g`. Reflects `bind_assoc`. -/
theorem pre_comp [LawfulMonad m] (f : α → m β) (g : β → m γ)
    (Q : m γ → Prop) (x : m α) :
    Pre f (Pre g Q) x ↔ Pre (fun a => f a >>= g) Q x := by
  simp [Pre, bind_assoc]

end

variable [Bind m]

/-! ### Named postcondition unfolding -/

@[simp] theorem notUB_iff (ub : m β) (f : α → m β) (x : m α) :
    notUB ub f x ↔ x >>= f ≠ ub := Iff.rfl

@[simp] theorem notTop_iff [Top (m β)] (f : α → m β) (x : m α) :
    notTop f x ↔ x >>= f ≠ ⊤ := Iff.rfl

@[simp] theorem notBottom_iff [Bot (m β)] (f : α → m β) (x : m α) :
    notBottom f x ↔ x >>= f ≠ ⊥ := Iff.rfl

@[simp] theorem leTarget_iff [LE (m β)] (f : α → m β) (t : m β) (x : m α) :
    leTarget f t x ↔ x >>= f ≤ t := Iff.rfl

@[simp] theorem geTarget_iff [LE (m β)] (f : α → m β) (t : m β) (x : m α) :
    geTarget f t x ↔ t ≤ x >>= f := Iff.rfl

/-- `notTop` is `notUB ⊤` by definition. -/
theorem notTop_eq_notUB_top [Top (m β)] (f : α → m β) :
    @notTop m _ α β _ f = notUB ⊤ f := rfl

/-- `notBottom` is `notUB ⊥` by definition. -/
theorem notBottom_eq_notUB_bot [Bot (m β)] (f : α → m β) :
    @notBottom m _ α β _ f = notUB ⊥ f := rfl

/-! ### Closure under monotone bind -/

/-- `leTarget` is **down-closed**: a smaller input achieves the same upper-bound postcondition.
Requires monotonicity of `(· >>= f)` and a preorder on `m β`. -/
theorem leTarget_of_le [Preorder (m α)] [Preorder (m β)] {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    {t : m β} {x y : m α} (hxy : x ≤ y) (hy : leTarget f t y) : leTarget f t x :=
  (hbind x y hxy).trans hy

/-- `notTop` is **down-closed**: an input below a safe one is safe.
Requires monotonicity of `(· >>= f)` and an `OrderTop` on `m β`. -/
theorem notTop_of_le [Preorder (m α)] [PartialOrder (m β)] [OrderTop (m β)] {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    {x y : m α} (hxy : x ≤ y) (hy : notTop f y) : notTop f x :=
  fun h => hy (eq_top_iff.mpr (h ▸ hbind x y hxy))

/-- `notBottom` is **up-closed**: an input above a non-trivial one remains non-trivial.
Requires monotonicity of `(· >>= f)` and an `OrderBot` on `m β`. -/
theorem notBottom_of_le [Preorder (m α)] [PartialOrder (m β)] [OrderBot (m β)] {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    {x y : m α} (hxy : x ≤ y) (hx : notBottom f x) : notBottom f y :=
  fun h => hx (eq_bot_iff.mpr (h ▸ hbind x y hxy))

/-- `geTarget` is **up-closed**: an input above a threshold-satisfying one still satisfies it.
Requires monotonicity of `(· >>= f)` and a preorder on `m β`. -/
theorem geTarget_of_le [Preorder (m α)] [Preorder (m β)] {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    {t : m β} {x y : m α} (hxy : x ≤ y) (hx : geTarget f t x) : geTarget f t y :=
  hx.trans (hbind x y hxy)

/-- `notUB ub` is down-closed when `ub = ⊤`. Equivalent to `notTop_of_le`. -/
theorem notUB_top_of_le [Preorder (m α)] [PartialOrder (m β)] [OrderTop (m β)] {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    {x y : m α} (hxy : x ≤ y) (hy : notUB ⊤ f y) : notUB ⊤ f x :=
  notTop_of_le hbind hxy hy

/-- `notUB ub` is up-closed when `ub = ⊥`. Equivalent to `notBottom_of_le`. -/
theorem notUB_bot_of_le [Preorder (m α)] [PartialOrder (m β)] [OrderBot (m β)] {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    {x y : m α} (hxy : x ≤ y) (hx : notUB ⊥ f x) : notUB ⊥ f y :=
  notBottom_of_le hbind hxy hx

/-! ### Threshold monotonicity -/

/-- `leTarget` is **monotone** in the threshold: loosening the upper bound admits more inputs. -/
theorem leTarget_mono_threshold [Preorder (m β)] {f : α → m β} {t t' : m β}
    (htt : t ≤ t') {x : m α} (hx : leTarget f t x) : leTarget f t' x :=
  hx.trans htt

/-- `geTarget` is **antitone** in the threshold: raising the lower bound restricts inputs. -/
theorem geTarget_antitone_threshold [Preorder (m β)] {f : α → m β} {t t' : m β}
    (htt : t ≤ t') {x : m α} (hx : geTarget f t' x) : geTarget f t x :=
  htt.trans hx

/-! ### Complete-lattice: greatest precondition for leTarget -/

/-- The **candidate greatest precondition** for `leTarget f t`:
the supremum of all inputs that achieve the postcondition. -/
def leTargetGreatest [SupSet (m α)] [LE (m β)]
    (f : α → m β) (t : m β) : m α :=
  sSup {x | x >>= f ≤ t}

/-- Under **join-preservation** (a hypothesis on `f`), the candidate greatest precondition
satisfies `leTarget f t`. -/
theorem leTargetGreatest_satisfies [CompleteLattice (m α)] [CompleteLattice (m β)]
    {f : α → m β}
    (hsSup : ∀ S : Set (m α), sSup S >>= f = sSup (S.image (· >>= f)))
    (t : m β) : leTarget f t (leTargetGreatest f t) :=
  calc sSup {x | x >>= f ≤ t} >>= f
      = sSup ({x | x >>= f ≤ t}.image (· >>= f)) := hsSup _
    _ ≤ t := sSup_le fun _ ⟨_, hx, he⟩ => he ▸ hx

/-- Under join-preservation, **adjointhood**: `x` satisfies `leTarget f t` iff
`x ≤ leTargetGreatest f t`. -/
theorem leTarget_greatest_iff [CompleteLattice (m α)] [CompleteLattice (m β)]
    {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    (hsSup : ∀ S : Set (m α), sSup S >>= f = sSup (S.image (· >>= f)))
    (t : m β) (x : m α) :
    leTarget f t x ↔ x ≤ leTargetGreatest f t :=
  ⟨fun h => le_sSup h, fun h =>
    (hbind _ _ h).trans (leTargetGreatest_satisfies hsSup t)⟩

/-- Under join-preservation, the **GaloisConnection** `(· >>= f) ⊣ leTargetGreatest f`. -/
theorem leTarget_gc [CompleteLattice (m α)] [CompleteLattice (m β)]
    {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    (hsSup : ∀ S : Set (m α), sSup S >>= f = sSup (S.image (· >>= f))) :
    GaloisConnection (fun x : m α => x >>= f) (leTargetGreatest f) :=
  fun x t => leTarget_greatest_iff hbind hsSup t x

/-- **Emptiness**: if no input achieves `leTarget f t`, the candidate equals `⊥`.
(Non-vacuous at the generic level; for `Catastrophic`, absorption ensures the satisfying
set always contains `⊥`, so this case never arises there.) -/
theorem leTargetGreatest_eq_bot_of_empty [CompleteLattice (m α)] [Preorder (m β)]
    {f : α → m β} {t : m β}
    (h : ∀ x : m α, ¬ leTarget f t x) : leTargetGreatest f t = ⊥ :=
  le_antisymm (sSup_le fun x hx => absurd hx (h x)) bot_le

/-! ### Complete-lattice: least precondition for geTarget -/

/-- The **candidate least precondition** for `geTarget f t`:
the infimum of all inputs that satisfy the lower-bound postcondition. -/
def geTargetCandidate [InfSet (m α)] [LE (m β)]
    (f : α → m β) (t : m β) : m α :=
  sInf {x | t ≤ x >>= f}

/-- Under **meet-preservation** (a hypothesis on `f`), the candidate satisfies `geTarget f t`. -/
theorem geTargetCandidate_satisfies_of_meetPreserving [CompleteLattice (m α)] [CompleteLattice (m β)]
    {f : α → m β}
    (hsInf : ∀ S : Set (m α), sInf S >>= f = sInf (S.image (· >>= f)))
    (t : m β) : geTarget f t (geTargetCandidate f t) :=
  calc t
      ≤ sInf ({x | t ≤ x >>= f}.image (· >>= f)) :=
        le_sInf fun _ ⟨_, hx, he⟩ => he ▸ hx
    _ = sInf {x | t ≤ x >>= f} >>= f := (hsInf _).symm

/-- Under meet-preservation, **adjointhood**: `t ≤ x >>= f` iff `geTargetCandidate f t ≤ x`. -/
theorem geTarget_least_iff_of_meetPreserving [CompleteLattice (m α)] [CompleteLattice (m β)]
    {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    (hsInf : ∀ S : Set (m α), sInf S >>= f = sInf (S.image (· >>= f)))
    (t : m β) (x : m α) :
    geTarget f t x ↔ geTargetCandidate f t ≤ x :=
  ⟨fun h => sInf_le h, fun hle =>
    (geTargetCandidate_satisfies_of_meetPreserving hsInf t).trans (hbind _ _ hle)⟩

/-- With arbitrary meet preservation the lower-threshold candidate is a left adjoint. -/
theorem geTarget_gc_of_meetPreserving [CompleteLattice (m α)] [CompleteLattice (m β)]
    {f : α → m β}
    (hbind : ∀ x y : m α, x ≤ y → x >>= f ≤ y >>= f)
    (hsInf : ∀ S : Set (m α), sInf S >>= f = sInf (S.image (· >>= f))) :
    GaloisConnection (geTargetCandidate f) (fun x : m α => x >>= f) :=
  fun t x => (geTarget_least_iff_of_meetPreserving hbind hsInf t x).symm

/-- **Emptiness**: if no input achieves `geTarget f t`, the candidate equals `⊤`.
(Non-vacuous at the generic level; for `Catastrophic`, absorption ensures the satisfying
set always contains `⊤`, so this case never arises there.) -/
theorem geTargetCandidate_eq_top_of_empty [CompleteLattice (m α)] [Preorder (m β)]
    {f : α → m β} {t : m β}
    (h : ∀ x : m α, ¬ geTarget f t x) : geTargetCandidate f t = ⊤ :=
  le_antisymm le_top (le_sInf fun x hx => absurd hx (h x))

end Silmaril.Semantics.Monadic.WP
