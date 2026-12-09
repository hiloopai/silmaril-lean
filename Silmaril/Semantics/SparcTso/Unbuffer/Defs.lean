module

public import Silmaril.Semantics.SparcTso.Buffered.Defs
public import Mathlib.Order.RelIso.Basic

/-!
# SPARC TSO: well-balanced pomsets and the underlying program order `U`

Kavanagh–Brookes (arXiv:1711.00931v4) §4.1, before Lemma 4.2.

* `Act.IsBufWrite` selects the buffer writes `A_b`.
* `Act.unbuffer` relabels `x̄ := v` as `x := v` and leaves every other label alone.
* `unbuffer P` is the paper's `U(P)`: delete every global write, then relabel the
  buffer writes. Its events are the non-global-write events of `P` (a subtype), so
  the paper's identification of reads and buffer writes of `P` with the
  corresponding events of `U(P)` is the subtype inclusion.
* `Balancing P` is the `ω` of Lemma 4.1: a label-respecting order isomorphism from
  the buffer writes of `P` to its global writes, stated with `Pomset.Iso` between
  `(P↾A_b)` relabelled by `Act.unbuffer` and `P↾A_w`, with `b <_P ω(b)` for every
  buffer write `b`. `WellBalanced P` asserts that one exists.
* `BufPairing P L L'` is the same pairing for a pomset run from buffer `L` to
  buffer `L'`. The sources are the entries of `L`, oldest first, then the buffer
  writes of `P`. The targets are the global writes of `P`, then the entries of
  `L'`. Both are ordered lexicographically: buffer positions by index, events by
  `<_P`. A `BufPairing` is a relation isomorphism between them that preserves
  `(location, value)` and puts each buffer write below its global write. With
  `L = L' = []` it is a `Balancing`.

Lemma 4.1 as printed claims an `ω` for every `P ∈ P_TSO(p)`, finite or not. The
infinite unrolling `I^ω_L` returns the empty buffer whatever is still pending, so
an infinite pomset can keep buffer writes that are never flushed; see
`Silmaril.Semantics.SparcTso.Unbuffer.Thms` for the checked witness and the
corrected statement.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

namespace Act

/-- A buffer write `x̄ := v` (in `A_b`). -/
def IsBufWrite : Act Loc Val → Prop
  | bufWrite _ _ => True
  | _ => False

instance : DecidablePred (IsBufWrite (Loc := Loc) (Val := Val)) := fun a => by
  cases a <;> unfold IsBufWrite <;> infer_instance

/-- The `(location, value)` written by a global or buffer write. -/
def entry : Act Loc Val → Option (Loc × Val)
  | write x v => some (x, v)
  | bufWrite x v => some (x, v)
  | _ => none

/-- `x̄ := v ↦ x := v`; all other labels are unchanged. -/
def unbuffer : Act Loc Val → Act Loc Val
  | bufWrite x v => write x v
  | a => a

end Act

open Pomset

/-- `U(P)`: delete the global writes of `P` and relabel its buffer writes `x̄ := v`
as `x := v`. The events of `U(P)` are the events of `P` that are not global writes. -/
def unbuffer (P : TPomset Loc Val) : TPomset Loc Val :=
  relabel Act.unbuffer (P.delete {a | a.IsWrite})

/-- Lemma 4.1's `ω`: an order isomorphism `P↾A_b → P↾A_w` sending `x̄ := v` to a
global write `x := v` above it. -/
structure Balancing (P : TPomset Loc Val) where
  /-- `ω`, as an isomorphism of `P↾A_b` (relabelled by `x̄ := v ↦ x := v`) with `P↾A_w`. -/
  toIso : Iso (relabel Act.unbuffer (P.restrict {a | a.IsBufWrite})) (P.restrict {a | a.IsWrite})
  /-- Each buffer write precedes its global write. -/
  lt_apply : ∀ b, P.lt b.1 (toIso.toEquiv b).1

/-- `P` is well-balanced: some `ω` as in Lemma 4.1 exists. -/
def WellBalanced (P : TPomset Loc Val) : Prop := Nonempty (Balancing P)

namespace BufPairing

/-- Events of `P` whose label satisfies `p`. -/
abbrev Ev (P : TPomset Loc Val) (p : Act Loc Val → Prop) := {e : P.E // p (P.label e)}

/-- The order of `P` on the events with labels in `p`. -/
def evLt (P : TPomset Loc Val) (p : Act Loc Val → Prop) (a b : Ev P p) : Prop := P.lt a.1 b.1

/-- The order of buffer positions `Fin n`. -/
def idxLt (n : ℕ) (i j : Fin n) : Prop := i < j

/-- Entries of the sources: the initial buffer, then the buffer writes. -/
def srcEntry (L : Buf Loc Val) (P : TPomset Loc Val) :
    Fin L.length ⊕ Ev P Act.IsBufWrite → Option (Loc × Val) :=
  Sum.elim (fun i => some (L.get i)) fun b => (P.label b.1).entry

/-- Entries of the targets: the global writes, then the final buffer. -/
def tgtEntry (P : TPomset Loc Val) (L : Buf Loc Val) :
    Ev P Act.IsWrite ⊕ Fin L.length → Option (Loc × Val) :=
  Sum.elim (fun w => (P.label w.1).entry) fun j => some (L.get j)

end BufPairing

open BufPairing in
/-- A FIFO pairing for `P` run from buffer `L` to buffer `L'`: the initial entries and
buffer writes, in order, correspond to the global writes and final entries, in order. -/
structure BufPairing (P : TPomset Loc Val) (L L' : Buf Loc Val) where
  /-- The correspondence, an isomorphism of the two lexicographic orders. -/
  f : Sum.Lex (idxLt L.length) (evLt P Act.IsBufWrite) ≃r
    Sum.Lex (evLt P Act.IsWrite) (idxLt L'.length)
  /-- Corresponding slots hold the same `(location, value)`. -/
  entry_eq : ∀ s, tgtEntry P L' (f s) = srcEntry L P s
  /-- A buffer write precedes its global write. -/
  causal : ∀ b w, f (.inr b) = .inl w → P.lt b.1 w.1

/-- The conditions of Lemma 4.1 in v4, on a bijection `ω` from the buffer writes to the
global writes: it is an order isomorphism, `ω(x̄ := v) = (y := w)` implies `y = x` and
`w = v`, and `b <_P ω(b)`. -/
def IsOmegaV4 (P : TPomset Loc Val)
    (ω : BufPairing.Ev P Act.IsBufWrite ≃ BufPairing.Ev P Act.IsWrite) : Prop :=
  (∀ b x v y u, P.label b.1 = .bufWrite x v → P.label (ω b).1 = .write y u → y = x ∧ u = v) ∧
    (∀ a b, P.lt (ω a).1 (ω b).1 ↔ P.lt a.1 b.1) ∧ ∀ b, P.lt b.1 (ω b).1

end Silmaril.Semantics.SparcTso
