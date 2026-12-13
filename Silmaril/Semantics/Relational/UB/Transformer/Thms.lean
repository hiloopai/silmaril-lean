module

public import Silmaril.Semantics.Relational.UB.Transformer.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Thms
public import Silmaril.Semantics.Relational.UB.WP.Thms
public import Mathlib.Order.Atoms
import Silmaril.Proofs.Semantics.Relational.UB.Transformer.Atoms

/-!
# Transformer preservation of catastrophic UB structure — theorems

Positive preservation lemmas and negative counterexamples for the three
transformer shapes (`Reader ρ`, `State σ`, `Except ε`) over `Catastrophic α`.

## Atomicity

`Catastrophic.pure a` is an atom in `Catastrophic α`.  In any nontrivial product
(`Nontrivial ρ` or `Nontrivial σ`) the lifted `Reader.pure a` and `State.pure a`
are **not** atoms: a fibre-mixed function separates ⊥ from `pure a`.

## Bind absorption (i)

Bind is **left-absorbing** at ⊤ and ⊥ in all three shapes, for arbitrary
continuations.  There is **no right absorption**: the negative examples show
`bind ⊥ (fun _ => ⊤) = ⊥ ≠ ⊤`.

## MonadLift preservation (ii)

`lift ⊤ = ⊤` and `lift ⊥ = ⊥` in all three shapes.  `lift` is monotone.

## Bind monotonicity

Bind is jointly monotone.  For `State`, the right-argument condition requires
`k a s' ≤ l a s'` for all *pairs* `(a, s')`; base-monad monotonicity alone is
insufficient (see `State.bind_mono_right`).

## WP transport

The WP of a bind reduces to the WP of the first stage under the continuation's
WP as postcondition.  For `State`, the postcondition ranges over **both**
result and returned state.

## Native error vs lifted UB (iii)

`Except.raiseError e` is a *defined* (non-UB) result.  `Except.lift ⊤ = ⊤` is
catastrophic.  `wp` distinguishes them: the lifted UB always fails, while the
error passes `wp` for a suitable postcondition.

-/

@[expose] public section

namespace Silmaril.Relational.UB

variable {α β γ ρ σ ε : Type*}

/-! ### Atomicity (iv) -/

/-- `Catastrophic.pure a = ↑{a}` is an atom in `Catastrophic α`. -/
theorem Catastrophic.pure_isAtom (a : α) : IsAtom (Catastrophic.pure a) :=
  Silmaril.Proofs.Relational.UB.Transformer.pure_isAtom a

/-- In a nontrivial environment type, `Reader.pure a` is **not** an atom:
the fibre-mixed witness `f r = if r = r₁ then Catastrophic.pure a else ⊥` lies
strictly between ⊥ and `Reader.pure a`. -/
theorem Reader.pure_not_isAtom [Nontrivial ρ] (a : α) :
    ¬ IsAtom (Reader.pure a : ρ → Catastrophic α) :=
  Silmaril.Proofs.Relational.UB.Transformer.reader_pure_not_isAtom a

/-- In a nontrivial state type, `State.pure a` is **not** an atom. -/
theorem State.pure_not_isAtom [Nontrivial σ] (a : α) :
    ¬ IsAtom (State.pure a : σ → Catastrophic (α × σ)) :=
  Silmaril.Proofs.Relational.UB.Transformer.state_pure_not_isAtom a

/-! ### Reader: bind absorption and lift (i, ii) -/

/-- Left top-absorption: a UB first stage propagates whatever the continuation. -/
theorem Reader.bind_top_left (k : α → ρ → Catastrophic β) :
    Reader.bind (fun _ => ⊤) k = fun _ => ⊤ := by
  funext r; exact Catastrophic.bind_top _

/-- Left bot-absorption: an empty first stage reaches no continuation. -/
theorem Reader.bind_bot_left (k : α → ρ → Catastrophic β) :
    Reader.bind (fun _ => ⊥) k = fun _ => ⊥ := by
  funext r; exact Catastrophic.bind_bot _

/-- **No right absorption** (at `Unit` environment): even when every continuation
is ⊤, an empty first stage reaches nothing. -/
theorem Reader.bind_not_right_absorbing :
    ∃ (x : Unit → Catastrophic Unit) (k : Unit → Unit → Catastrophic Unit),
      Reader.bind x k ≠ (fun _ => ⊤) ∧ ∀ a r, k a r = ⊤ := by
  refine ⟨fun _ => ⊥, fun _ _ => ⊤, ?_, fun _ _ => rfl⟩
  intro h
  have h1 := congr_fun h ()
  simp only [Reader.bind, Catastrophic.bind_bot] at h1
  exact bot_ne_top h1

/-- `lift ⊤ = fun _ => ⊤`: base UB lifts to Reader ⊤. -/
theorem Reader.lift_top : Reader.lift (ρ := ρ) (⊤ : Catastrophic α) = fun _ => ⊤ := rfl

/-- `lift ⊥ = fun _ => ⊥`: empty base lifts to Reader ⊥. -/
theorem Reader.lift_bot : Reader.lift (ρ := ρ) (⊥ : Catastrophic α) = fun _ => ⊥ := rfl

/-- `lift` is monotone: refinement of the base lifts pointwise. -/
theorem Reader.lift_mono {x y : Catastrophic α} (h : x ≤ y) :
    Reader.lift (ρ := ρ) x ≤ Reader.lift y :=
  fun _ => h

/-! ### Reader: bind monotonicity -/

/-- Bind is monotone in its left argument. -/
theorem Reader.bind_mono_left {x y : ρ → Catastrophic α} {k : α → ρ → Catastrophic β}
    (hxy : x ≤ y) : Reader.bind x k ≤ Reader.bind y k :=
  fun r => Catastrophic.bind_mono (hxy r) (fun _ => le_refl _)

/-- Bind is monotone in its right argument when the continuation is pointwise ≤. -/
theorem Reader.bind_mono_right {x : ρ → Catastrophic α} {k l : α → ρ → Catastrophic β}
    (hkl : ∀ a r, k a r ≤ l a r) : Reader.bind x k ≤ Reader.bind x l :=
  fun r => Catastrophic.bind_mono (le_refl _) (fun a => hkl a r)

/-- Bind is jointly monotone. -/
theorem Reader.bind_mono {x y : ρ → Catastrophic α} {k l : α → ρ → Catastrophic β}
    (hxy : x ≤ y) (hkl : ∀ a r, k a r ≤ l a r) : Reader.bind x k ≤ Reader.bind y l :=
  fun r => Catastrophic.bind_mono (hxy r) (fun a => hkl a r)

/-! ### Reader: WP transport -/

/-- WP of a Reader bind at fibre `r`, reducing to the base `wp_bind`. -/
theorem Reader.wp_bind_iff (x : ρ → Catastrophic α) (k : α → ρ → Catastrophic β)
    (Q : β → Prop) (r : ρ) :
    Catastrophic.wp Q (Reader.bind x k r) ↔
      Catastrophic.wp (fun a => Catastrophic.wp Q (k a r)) (x r) := by
  simp only [Reader.bind, Catastrophic.wp_bind]

/-- Lifting a base computation preserves its WP at each environment. -/
theorem Reader.wp_lift_iff (x : Catastrophic α) (Q : α → Prop) (r : ρ) :
    Catastrophic.wp Q (Reader.lift x r) ↔ Catastrophic.wp Q x := Iff.rfl

/-- WP of `Reader.pure a` at any fibre: reduces to `Q a`. -/
theorem Reader.wp_pure_iff (a : α) (Q : α → Prop) (r : ρ) :
    Catastrophic.wp Q (Reader.pure a r) ↔ Q a := by
  simp only [Reader.pure, Catastrophic.wp_pure]

/-- Explicit flat WP for Reader bind: `x r` is defined and every result of
`x r` has a safe, `Q`-satisfying continuation. -/
theorem Reader.wp_bind_forall (x : ρ → Catastrophic α) (k : α → ρ → Catastrophic β)
    (Q : β → Prop) (r : ρ) :
    Catastrophic.wp Q (Reader.bind x k r) ↔
      x r ≠ ⊤ ∧ ∀ a ∈ (x r).forget, Catastrophic.wp Q (k a r) := by
  rw [Reader.bind, Catastrophic.wp_bind, Catastrophic.wp_iff]

/-! ### State: bind absorption and lift (i, ii) -/

/-- Left top-absorption for the State shape. -/
theorem State.bind_top_left (k : α → σ → Catastrophic (β × σ)) :
    State.bind (fun _ => ⊤) k = fun _ => ⊤ := by
  funext s; exact Catastrophic.bind_top _

/-- Left bot-absorption for the State shape. -/
theorem State.bind_bot_left (k : α → σ → Catastrophic (β × σ)) :
    State.bind (fun _ => ⊥) k = fun _ => ⊥ := by
  funext s; exact Catastrophic.bind_bot _

/-- `lift ⊤ = fun _ => ⊤` for State. -/
theorem State.lift_top : State.lift (σ := σ) (⊤ : Catastrophic α) = fun _ => ⊤ := by
  funext s; simp only [State.lift, Catastrophic.map, Catastrophic.bind_top]

/-- `lift ⊥ = fun _ => ⊥` for State. -/
theorem State.lift_bot : State.lift (σ := σ) (⊥ : Catastrophic α) = fun _ => ⊥ := by
  funext s; simp only [State.lift, Catastrophic.map, Catastrophic.bind_bot]

/-- `lift` is monotone for State. -/
theorem State.lift_mono {x y : Catastrophic α} (h : x ≤ y) :
    State.lift (σ := σ) x ≤ State.lift y :=
  fun _ => Catastrophic.bind_mono h (fun _ => le_refl _)

/-! ### State: bind monotonicity

For the State shape, monotonicity in the continuation requires `k a s' ≤ l a s'`
for all *pairs* `(a, s')`.  Base-monad monotonicity alone is insufficient. -/

/-- Bind is monotone in its left argument (over the initial state). -/
theorem State.bind_mono_left {x y : σ → Catastrophic (α × σ)}
    {k : α → σ → Catastrophic (β × σ)} (hxy : x ≤ y) :
    State.bind x k ≤ State.bind y k :=
  fun s => Catastrophic.bind_mono (hxy s) (fun _ => le_refl _)

/-- Bind is monotone in its right argument: requires `k a s' ≤ l a s'` for all
result-state pairs `(a, s')`, not just for all results `a`. -/
theorem State.bind_mono_right {x : σ → Catastrophic (α × σ)}
    {k l : α → σ → Catastrophic (β × σ)} (hkl : ∀ a s', k a s' ≤ l a s') :
    State.bind x k ≤ State.bind x l :=
  fun _ => Catastrophic.bind_mono (le_refl _) (fun p => hkl p.1 p.2)

/-- Bind is jointly monotone for State. -/
theorem State.bind_mono {x y : σ → Catastrophic (α × σ)}
    {k l : α → σ → Catastrophic (β × σ)} (hxy : x ≤ y) (hkl : ∀ a s', k a s' ≤ l a s') :
    State.bind x k ≤ State.bind y l :=
  fun s => Catastrophic.bind_mono (hxy s) (fun p => hkl p.1 p.2)

/-! ### State: WP transport

The postcondition must range over **both** result and returned state.
Lifting from base-monad monotonicity alone does not give the correct form. -/

/-- WP of a State bind at initial state `s`: postcondition `Q b s''` ranges
over both the final result `b` **and** the final state `s''`. -/
theorem State.wp_bind_iff (x : σ → Catastrophic (α × σ)) (k : α → σ → Catastrophic (β × σ))
    (Q : β → σ → Prop) (s : σ) :
    Catastrophic.wp (fun (b, s'') => Q b s'') (State.bind x k s) ↔
      Catastrophic.wp
        (fun (a, s') => Catastrophic.wp (fun (b, s'') => Q b s'') (k a s'))
        (x s) := by
  simp only [State.bind, Catastrophic.wp_bind]

/-- WP of `State.pure a` at state `s`: reduces to `Q a s`. -/
theorem State.wp_pure_iff (a : α) (Q : α → σ → Prop) (s : σ) :
    Catastrophic.wp (fun (b, s') => Q b s') (State.pure a s) ↔ Q a s := by
  simp only [State.pure, Catastrophic.wp_pure]

/-- WP of a lifted base computation: the state is threaded through unchanged. -/
theorem State.wp_lift_iff (x : Catastrophic α) (Q : α → σ → Prop) (s : σ) :
    Catastrophic.wp (fun (a, s') => Q a s') (State.lift x s) ↔
      Catastrophic.wp (fun a => Q a s) x := by
  simp only [State.lift, Catastrophic.wp_map, Function.comp_def]

/-! ### Except: native error vs lifted UB (iii) -/

/-- A native error is a **defined** result — strictly below ⊤. -/
theorem Except.raiseError_ne_top (e : ε) :
    (Except.raiseError e : Catastrophic (_root_.Except ε α)) ≠ ⊤ :=
  Catastrophic.pure_ne_top _

/-- The lifted base UB is catastrophic: `lift ⊤ = ⊤`. -/
theorem Except.lift_top :
    Except.lift (ε := ε) (⊤ : Catastrophic α) = (⊤ : Catastrophic (_root_.Except ε α)) := by
  simp only [Except.lift, Catastrophic.map, Catastrophic.bind_top]

/-- `lift ⊥ = ⊥`. -/
theorem Except.lift_bot :
    Except.lift (ε := ε) (⊥ : Catastrophic α) = (⊥ : Catastrophic (_root_.Except ε α)) := by
  simp only [Except.lift, Catastrophic.map, Catastrophic.bind_bot]

/-- A native error is strictly below the lifted base UB. -/
theorem Except.raiseError_lt_lift_top (e : ε) :
    (Except.raiseError e : Catastrophic (_root_.Except ε α)) <
    Except.lift (⊤ : Catastrophic α) :=
  Except.lift_top ▸ lt_top_iff_ne_top.mpr (Except.raiseError_ne_top e)

/-- `lift` is monotone. -/
theorem Except.lift_mono {x y : Catastrophic α} (h : x ≤ y) :
    Except.lift (ε := ε) x ≤ Except.lift y :=
  Catastrophic.bind_mono h (fun _ => le_refl _)

/-! ### Except: left absorption -/

theorem Except.bind_top_left (k : α → Catastrophic (_root_.Except ε β)) :
    Except.bind (⊤ : Catastrophic (_root_.Except ε α)) k = ⊤ :=
  Catastrophic.bind_top _

theorem Except.bind_bot_left (k : α → Catastrophic (_root_.Except ε β)) :
    Except.bind (⊥ : Catastrophic (_root_.Except ε α)) k = ⊥ :=
  Catastrophic.bind_bot _

/-- **No right absorption** (at `Unit`): an empty first stage reaches no continuation. -/
theorem Except.bind_not_right_absorbing :
    ∃ (x : Catastrophic (_root_.Except ε Unit))
      (k : Unit → Catastrophic (_root_.Except ε Unit)),
      Except.bind x k ≠ ⊤ ∧ ∀ a, k a = ⊤ := by
  refine ⟨⊥, fun _ => ⊤, ?_, fun _ => rfl⟩
  rw [Except.bind_bot_left]
  exact bot_ne_top

/-! ### Except: bind monotonicity -/

/-- Bind is monotone in its left argument. -/
theorem Except.bind_mono_left {x y : Catastrophic (_root_.Except ε α)}
    {k : α → Catastrophic (_root_.Except ε β)} (hxy : x ≤ y) :
    Except.bind x k ≤ Except.bind y k :=
  Catastrophic.bind_mono hxy (fun _ => le_refl _)

/-- Bind is monotone in its right argument: for `.ok` results.
Error branches are fixed by their error value and cannot be changed by `k`. -/
theorem Except.bind_mono_right {x : Catastrophic (_root_.Except ε α)}
    {k l : α → Catastrophic (_root_.Except ε β)} (hkl : ∀ a, k a ≤ l a) :
    Except.bind x k ≤ Except.bind x l :=
  Catastrophic.bind_mono (le_refl _) fun e =>
    match e with
    | .ok a    => hkl a
    | .error _ => le_refl _

/-- Bind is jointly monotone. -/
theorem Except.bind_mono {x y : Catastrophic (_root_.Except ε α)}
    {k l : α → Catastrophic (_root_.Except ε β)}
    (hxy : x ≤ y) (hkl : ∀ a, k a ≤ l a) :
    Except.bind x k ≤ Except.bind y l :=
  Catastrophic.bind_mono hxy fun e =>
    match e with
    | .ok a    => hkl a
    | .error _ => le_refl _

/-! ### Except: WP transport -/

/-- WP for `Except.pure a`: holds iff `Q (.ok a)`. -/
theorem Except.wp_pure_iff (a : α) (Q : _root_.Except ε α → Prop) :
    Catastrophic.wp Q (Except.pure a) ↔ Q (.ok a) := by
  simp only [Except.pure, Catastrophic.wp_pure]

/-- WP for `raiseError e`: holds iff `Q (.error e)`. -/
theorem Except.wp_raiseError_iff (e : ε) (Q : _root_.Except ε α → Prop) :
    Catastrophic.wp Q (Except.raiseError e) ↔ Q (.error e) := by
  simp only [Except.raiseError, Catastrophic.wp_pure]

/-- WP for `lift x`: reduces to the base WP with postcondition lifted to `.ok`. -/
theorem Except.wp_lift_iff (x : Catastrophic α) (Q : _root_.Except ε α → Prop) :
    Catastrophic.wp Q (Except.lift x) ↔ Catastrophic.wp (Q ∘ .ok) x := by
  simp only [Except.lift, Catastrophic.wp_map, Function.comp_def]

/-- WP for an Except bind: `.ok` results route through the continuation; `.error`
values satisfy the postcondition directly. -/
theorem Except.wp_bind_iff (x : Catastrophic (_root_.Except ε α))
    (k : α → Catastrophic (_root_.Except ε β)) (Q : _root_.Except ε β → Prop) :
    Catastrophic.wp Q (Except.bind x k) ↔
      Catastrophic.wp (fun e => match e with
        | .ok a    => Catastrophic.wp Q (k a)
        | .error e => Q (.error e)) x := by
  simp only [Except.bind, Catastrophic.wp_bind]
  apply Iff.of_eq; congr 1
  funext e
  cases e with
  | ok a    => rfl
  | error e => simp only [Catastrophic.wp_pure]

/-! ### Except: WP separates native errors from lifted UB (iii) -/

/-- Lifted UB always fails `wp`. -/
theorem Except.wp_lift_top_false (Q : _root_.Except ε α → Prop) :
    ¬ Catastrophic.wp Q (Except.lift (ε := ε) (⊤ : Catastrophic α)) := by
  rw [Except.lift_top]; exact Catastrophic.wp_top

/-- A native error passes `wp` for a postcondition that accepts errors. -/
theorem Except.wp_raiseError_error_true (e : ε) :
    Catastrophic.wp
      (fun e' : _root_.Except ε Unit => match e' with | .error _ => True | .ok _ => False)
      (Except.raiseError e) := by
  simp only [Except.raiseError, Catastrophic.wp_pure]

/-! ### Safety under lift

For Reader and State these equivalences are pointwise. Quantifying over
an empty environment or state type could make a global safety claim vacuous. -/

theorem Reader.lift_ne_top_iff (x : Catastrophic α) (r : ρ) :
    Reader.lift x r ≠ ⊤ ↔ x ≠ ⊤ := Iff.rfl

theorem State.lift_ne_top_iff (x : Catastrophic α) (s : σ) :
    State.lift x s ≠ ⊤ ↔ x ≠ ⊤ := by
  simpa only [Catastrophic.wp_true_iff] using State.wp_lift_iff x (fun _ _ => True) s

theorem Except.lift_ne_top_iff (x : Catastrophic α) :
    Except.lift (ε := ε) x ≠ ⊤ ↔ x ≠ ⊤ := by
  simpa only [Function.comp_def, Catastrophic.wp_true_iff] using
    Except.wp_lift_iff (ε := ε) x (fun _ => True)

end Silmaril.Relational.UB
