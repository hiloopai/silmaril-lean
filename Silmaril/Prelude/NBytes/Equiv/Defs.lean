module

public import Silmaril.Prelude.NBytes.Defs

/-! # Denotational equivalence and normal form for `NBytes`

Two `NBytes` trees are **denotationally equivalent** when they yield the same byte
sequence under `NBytes.toList`:

  `NBytes.Equiv a b  ↔  a.toList = b.toList`

The induced `Setoid` is exposed as the **named definition** `NBytes.setoid` — not a
global `Setoid NBytes` instance.  `NBytes = NTree (Nat × Nat)` is an `abbrev`, so a
global instance would clash with any `Setoid (NTokens (Nat × Nat))` instance
(since `NTokens (Nat × Nat) = NTree (Nat × Nat)` by the same route).  Bring the
setoid into scope locally with:

  `letI : Setoid NBytes := NBytes.setoid`

or open the namespace and use `NBytes.Equiv` directly.  The relation is **independent
of tree shape**: a flat branch of single-byte leaves and a nested tree packing the
same bytes into multi-byte leaves are equivalent, even when structurally different.

## Normal form

`NBytes.normalize t` is the **canonical flat representative**: a single-level branch
where each child is a single-byte leaf `rawPayload 1 b` for each byte `b` in `t.toList`.  For
the empty byte sequence this is the empty branch `NTree.branch [] [] 0`.

Properties proved in `Silmaril.Prelude.NBytes.Equiv.Thms`:
- `normalize_wf`      : `(normalize t).wf = true`
- `normalize_equiv`   : `normalize t ≈ t`
- `normalize_idempotent` : `normalize (normalize t) = normalize t`
- `equiv_iff_normalize_eq` : `a ≈ b ↔ normalize a = normalize b`

## Structural vs. denotational equality

| Kind | Statement | Implies `=`? |
|------|-----------|--------------|
| Structural (`=`)   | `NTree.branch …` constructor equality | yes |
| Denotational (`≈`) | `a.toList = b.toList`                 | no in general |

**Chunk identity** (which leaves a tree partitions bytes into) is not preserved by
`≈`.  `branch [leaf (2, 0xBEEF)] [2] 2` and `branch [leaf (1, 0xEF), leaf (1, 0xBE)] [1, 1] 2`
are denotationally equal (both give `[0xEF, 0xBE]`) but structurally distinct.

## Ill-formed trees

`≈` and `normalize` are defined for every `NBytes`, including trees with wrong cache.
Well-formedness (`wf`) is only needed for `get?_spec` and `toList_length`, not for
equivalence or normal-form results.
-/

@[expose] public section
namespace Silmaril.NBytes

/-- Two byte trees denote the same byte sequence. -/
@[reducible] def Equiv (a b : NBytes) : Prop := a.toList = b.toList

/-- The `Setoid NBytes` induced by denotational equality.

    **Named definition, not a global instance.**  `NBytes` is an abbreviation of
    `NTree (Nat × Nat)`, so a global `Setoid NBytes` instance would conflict with
    any `Setoid (NTokens (Nat × Nat))` instance during typeclass search.  Bring it
    into scope with `letI : Setoid NBytes := NBytes.setoid`. -/
def setoid : Setoid NBytes where
  r     := Equiv
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The quotient of `NBytes` by denotational equivalence. -/
def Q : Type := Quotient NBytes.setoid

/-- Inject an `NBytes` tree into the quotient. -/
def Q.mk (t : NBytes) : NBytes.Q := Quotient.mk NBytes.setoid t

/-- Lift a function on `NBytes` through the quotient. -/
def Q.lift.{v} {α : Sort v} (f : NBytes → α)
    (h : ∀ a b, NBytes.Equiv a b → f a = f b) : NBytes.Q → α :=
  Quotient.lift f (fun _ _ hab => h _ _ hab)

/-- The quotient `sound` direction: equal denotations give the same `Q` element. -/
theorem Q.sound {a b : NBytes} (h : NBytes.Equiv a b) : Q.mk a = Q.mk b :=
  Quotient.sound h

/-- The canonical flat representative of a byte tree.

    Every byte in `t.toList` becomes a single-byte leaf `rawPayload 1 b` in a flat branch.
    The shape is always a width-`k` flat branch (`k = t.toList.length`), regardless
    of the input tree's structure.

    - Reads through `toList` only; cache values are ignored.
    - Always well-formed.
    - Equal normal forms imply equal (and vice versa) byte sequences.

    **Packed-chunk identity is not preserved**: two trees with different chunk
    partitions but the same byte sequence have the same normal form. -/
def normalize (t : NBytes) : NBytes :=
  let bs := t.toList
  let n  := bs.length
  NTree.branch (bs.map (fun b => NTree.leaf (rawPayload 1 b))) (List.replicate n 1) n

end Silmaril.NBytes
