module

public import Silmaril.Formats.Compression.Lossless.Defs
public import Mathlib.Order.WithBot
public import Mathlib.Order.CompleteLattice.Basic

/-! # The order layer of codec tables

Three ordered structures, kept distinct:

- **Relations.** `Rel α = Bytes → α → Prop` (byte extensions are
  `Extension = Rel Bytes`) is Mathlib's pointwise complete lattice into `Prop`.
  `Rel.le`, `union`, `inter` and `empty` are `≤`, `⊔`, `⊓` and `⊥` (`Thms`).
- **Families on a fixed name set.** `Family α S = S → Rel α` is the pointwise
  lattice. Every name is present.
- **Partial maps on an ambient name type.** `PMap α K = K → WithBot (Rel α)`.
  `WithBot (Rel α)` is `Option (Rel α)`, ordered with `none = ⊥` strictly
  below `some ⊥` (missing below present-but-empty), and the pointwise lattice
  gives meet and join. A finite `Table α K` reads as a partial map
  (`Table.toPMap`). Table inclusion, `join` and `meet` are the pointwise order,
  `⊔` and `⊓`, over the union and intersection of supports. Finite tables have
  no top when `K` is infinite (`Thms.no_top`).

The fixed-support fiber embeds into tables. `register emb elems F` binds every
name of a finite `S`, listed by `elems`, along an injective `emb : S → K`,
including names whose extension is `⊥`.

**Bottom fill.** `fill P` reads a missing name as `⊥`, so it identifies `none`
with `some ⊥`. `fullyPresent t` binds every name and `pruneBottom t` drops the
names whose extension is `⊥`. On arbitrary partial maps,
`fill ⊣ fullyPresent` and `pruneBottom ⊣ fill` are Galois connections. For
finite tables, `Table.pruneBottom` restricts the total side to maps with a
finite nonbottom support. `fullyPresent` of a total map is generally not
finite. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

/-- Extensions indexed by a fixed name set; every name present. -/
abbrev Family (α : Type u) (S : Type) := S → Rel α

/-- Partial maps from ambient names to extensions; `⊥ = none` is missing. -/
abbrev PMap (α : Type u) (K : Type) := K → WithBot (Rel α)

variable {K : Type}

/-- A finite table as a partial map. -/
def Table.toPMap (t : Table α K) : PMap α K := t.bindings

/-- Bottom fill: missing names read as the empty extension. -/
def fill (P : PMap α K) : Family α K := fun k => (P k).getD ⊥

/-- Bind every name to its extension, including `⊥`. -/
def fullyPresent (t : Family α K) : PMap α K := fun k => (t k : WithBot (Rel α))

open Classical in
/-- Drop names whose extension is `⊥`. -/
noncomputable def pruneBottom (t : Family α K) : PMap α K :=
  fun k => if t k = ⊥ then ⊥ else (t k : WithBot (Rel α))

/-- A total map whose nonbottom names lie in `support`. -/
def FiniteNonbottom (t : Family α K) (support : List K) : Prop := ∀ k, t k ≠ ⊥ → k ∈ support

open Classical in
/-- `pruneBottom` as a finite table, for a total map with finite nonbottom support. -/
noncomputable def Table.pruneBottom (t : Family α K) (support : List K)
    (finite : FiniteNonbottom t support) : Table α K where
  bindings := Lossless.pruneBottom t
  support := support
  supported k h := by
    unfold Lossless.pruneBottom at h
    by_cases bottom : t k = ⊥
    · simp [bottom] at h
      exact absurd h (by simp [WithBot.none_eq_bot.symm])
    · exact finite k bottom

/-- Register every name of a finite `S` (listed by `elems`) along `emb`. -/
def register {S : Type} [DecidableEq K] (emb : S → K) (elems : List S) (F : Family α S) : Table α K where
  bindings k :=
    match elems.find? (fun s => emb s == k) with
    | some s => some (F s)
    | none => none
  support := elems.map emb
  supported k h := by
    split at h
    · rename_i s found
      have := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      simp at this
      exact List.mem_map.mpr ⟨s, mem, this⟩
    · simp at h

end Silmaril.Formats.Compression.Lossless
