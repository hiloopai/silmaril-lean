module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs

/-! # Finite codec tables: ids to decoder-independent extensions

A **codec extension** relates stored bytes to the plain bytes they denote. It
is a relation, not a decoder: absent stored forms, non-determinism and
unspecified inputs are all expressible. A **codec table** maps ids (Parquet
codec numbers, Feather codec names, HTTP coding names, …) to extensions on a
finite support.

The two ways an id can carry no meaning stay distinct:

- *missing* (`t id = none`): the table says nothing about the id;
- *empty* (`t id = some Extension.empty`): the id is bound, and no stored bytes
  are admitted.

`Bound t id` and `lookup` see the difference. `interpret`, which reads a missing
id as empty, is only for monotonicity statements.

Order is extensional: `Extension.le` is pointwise inclusion, and `t ≤ u`
(`Table.le`) says every binding of `t` is bound in `u` to a wider extension.
`join` and `meet` act on fixed names by relational union and intersection. They
are the least upper and greatest lower bounds of that preorder.

Joins promise no checker policy. A join of two deterministic extensions need not
be deterministic (`Thms.join_not_deterministic`). Runnable checkers (`Checker`,
the shape of `Registry.Whole`) are optional and are related to an extension only by a
separate soundness predicate. They are never part of an extension's definition.

`EncodableUpTo t id n` says every plain byte string of length at most `n` has
some stored form under `id`. It is monotone in the table and antitone in `n`. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

/-- Stored bytes related to the plain bytes they denote: the byte instance of `Rel`. -/
abbrev Extension := Rel Bytes

namespace Extension

/-- Pointwise inclusion. -/
def le (e f : Extension) : Prop := ∀ stored plain, e stored plain → f stored plain

/-- Admits nothing. -/
def empty : Extension := fun _ _ => False

/-- Relational union. -/
def union (e f : Extension) : Extension := fun stored plain => e stored plain ∨ f stored plain

/-- Relational intersection. -/
def inter (e f : Extension) : Extension := fun stored plain => e stored plain ∧ f stored plain

/-- Each stored form denotes at most one plain form. -/
def Deterministic (e : Extension) : Prop :=
  ∀ stored plain plain', e stored plain → e stored plain' → plain = plain'

end Extension

/-- A codec table: an extension for each bound id, with finite support. -/
structure Table (Id : Type) where
  bindings : Id → Option Extension
  support : List Id
  supported : ∀ id, (bindings id).isSome → id ∈ support

variable {Id : Type}

/-- The extension bound to `id`, or `none` if `id` is missing. -/
def Table.lookup (t : Table Id) (id : Id) : Option Extension := t.bindings id

/-- `id` is bound, possibly to the empty extension. -/
def Table.Bound (t : Table Id) (id : Id) : Prop := (t.lookup id).isSome

/-- The table with no bindings. -/
def Table.none : Table Id := ⟨fun _ => .none, [], fun _ h => by simp at h⟩

/-- Read a missing id as the empty extension. Use only where missing and empty
should not be told apart, such as monotonicity. -/
def Table.interpret (t : Table Id) (id : Id) : Extension :=
  match t.lookup id with
  | .none => Extension.empty
  | .some e => e

/-- `stored` denotes `plain` under the extension bound to `id`. False for a missing id. -/
def Table.Decodes (t : Table Id) (id : Id) (stored plain : List UInt8) : Prop :=
  ∃ e, t.lookup id = .some e ∧ e stored plain

/-- Every binding of `t` is bound in `u` to a wider extension. -/
def Table.le (t u : Table Id) : Prop :=
  ∀ id e, t.lookup id = .some e → ∃ f, u.lookup id = .some f ∧ e.le f

/-- Every plain byte string of length at most `n` has some stored form under `id`. -/
def Table.EncodableUpTo (t : Table Id) (id : Id) (n : Nat) : Prop :=
  ∀ plain : List UInt8, plain.length ≤ n → ∃ stored, t.Decodes id stored plain

/-- Fixed-name join: bound where either is bound, with the union where both are. -/
def Table.join (t u : Table Id) : Table Id where
  bindings id :=
    match t.lookup id, u.lookup id with
    | .some e, .some f => .some (e.union f)
    | .some e, .none => .some e
    | .none, .some f => .some f
    | .none, .none => .none
  support := t.support ++ u.support
  supported id h := by
    cases ht : t.bindings id <;> cases hu : u.bindings id <;>
      simp_all [Table.lookup, t.supported id, u.supported id]

/-- Fixed-name meet: bound where both are bound, to the intersection. -/
def Table.meet (t u : Table Id) : Table Id where
  bindings id :=
    match t.lookup id, u.lookup id with
    | .some e, .some f => .some (e.inter f)
    | _, _ => .none
  support := t.support
  supported id h := by
    cases ht : t.bindings id <;> cases hu : u.bindings id <;>
      simp_all [Table.lookup, t.supported id]

/-- An optional runnable checker for an extension. It has the same type as
`Registry.Whole`, so registry decoders are checkers without importing the registry. -/
abbrev Checker := List UInt8 → Option (List UInt8)

/-- A checker is sound for an extension when every result it returns is admitted. -/
def Checker.Sound (run : Checker) (e : Extension) : Prop :=
  ∀ stored plain, run stored = .some plain → e stored plain

end Silmaril.Formats.Compression.Lossless
