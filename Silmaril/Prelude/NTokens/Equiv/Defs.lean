module

public import Silmaril.Prelude.NTokens.Defs

/-! # Denotational equivalence and normal form for `NTokens`

Two `NTokens τ` trees are **denotationally equivalent** when they yield the same
token sequence under `NTokens.toList`:

  `NTokens.Equiv a b  ↔  a.toList = b.toList`

The induced `Setoid` is exposed as the **named definition** `NTokens.setoid` — not a
global `Setoid (NTokens τ)` instance.  `NTokens τ = NTree τ` is an `abbrev`, so for
`τ := Nat × Nat` a global instance would conflict with any `Setoid NBytes` instance
(since `NBytes = NTree (Nat × Nat)`).  Bring it into scope with:

  `letI : Setoid (NTokens τ) := NTokens.setoid τ`

The relation is **independent of tree shape**: a flat branch of singleton leaves and a
nested tree holding the same tokens are equivalent, even when structurally different.

## Normal form

`NTokens.normalize t` is the **canonical flat representative**: a single-level branch
where each child is a singleton leaf `NTree.leaf tok` for each token in `t.toList`.

Properties proved in `Silmaril.Prelude.NTokens.Equiv.Thms`:
- `normalize_wf`             : `(normalize t).wf = true`
- `normalize_equiv`          : `normalize t ≈ t`
- `normalize_idempotent`     : `normalize (normalize t) = normalize t`
- `equiv_iff_normalize_eq`   : `a ≈ b ↔ normalize a = normalize b`

## Token vs. byte normal forms

The `NTokens` normal form is cleaner than the `NBytes` one: since `toList` returns
actual `τ` values (not byte-range naturals), the round-trip identity
`toList (normalize t) = toList t` holds without any range argument.

## Structural vs. denotational equality

| Kind | Statement | Implies `=`? |
|------|-----------|--------------|
| Structural (`=`)   | `NTree.branch …` constructor equality | yes |
| Denotational (`≈`) | `a.toList = b.toList`                 | no in general |

Different branching structures holding the same tokens are equivalent but not equal.
-/

@[expose] public section
namespace Silmaril.NTokens

universe u

variable {τ : Type u}

/-- Two token trees denote the same token sequence. -/
@[reducible] def Equiv (a b : NTokens τ) : Prop := a.toList = b.toList

/-- The `Setoid (NTokens τ)` induced by denotational equality.

    **Named definition, not a global instance.**  `NTokens τ` is an abbreviation of
    `NTree τ`, so for `τ := Nat × Nat` a global instance would conflict with any
    `Setoid NBytes` instance.  Bring it into scope with
    `letI : Setoid (NTokens τ) := NTokens.setoid τ`. -/
def setoid (τ : Type u) : Setoid (NTokens τ) where
  r     := Equiv
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The quotient of `NTokens τ` by denotational equivalence. -/
def Q (τ : Type u) : Type u := Quotient (NTokens.setoid τ)

/-- Inject an `NTokens τ` tree into the quotient. -/
def Q.mk (t : NTokens τ) : NTokens.Q τ := Quotient.mk (NTokens.setoid τ) t

/-- Lift a function on `NTokens τ` through the quotient. -/
def Q.lift.{v} {τ : Type u} {α : Sort v} (f : NTokens τ → α)
    (h : ∀ a b, NTokens.Equiv a b → f a = f b) : NTokens.Q τ → α :=
  Quotient.lift f (fun _ _ hab => h _ _ hab)

/-- The quotient `sound` direction: equal denotations give the same `Q` element. -/
theorem Q.sound {a b : NTokens τ} (h : NTokens.Equiv a b) : Q.mk a = Q.mk b :=
  Quotient.sound h

/-- The canonical flat representative of a token tree.

    Every token in `t.toList` becomes a singleton leaf `NTree.leaf tok` in a flat branch.
    The shape is always a width-`k` flat branch (`k = t.toList.length`), regardless
    of the input tree's structure.

    - Reads through `toList` only; cache values are ignored.
    - Always well-formed.
    - Equal normal forms imply equal (and vice versa) token sequences.
    - The round-trip `toList (normalize t) = toList t` holds without range assumptions
      (tokens have no byte-range constraint). -/
def normalize (t : NTokens τ) : NTokens τ :=
  let toks := t.toList
  let n    := toks.length
  NTree.branch (toks.map NTree.leaf) (List.replicate n 1) n

end Silmaril.NTokens
