module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Defs

/-! # A ranked silent entry row

#8332's `SilentSource` requires the entry `br L p` to jump to a visible block.
Here `L` may be silent.

**Entry rows** (`E`, a predicate on labels). The silent prefix reached from
the entry runs only through blocks labelled in `E`. Every block labelled in
`E`
- is call-free;
- jumps only to block labels, never to an ordered exit;
- reaches silent blocks only inside `E`.

If the entry label's block is silent, its label is in `E`. The ranking of
#8332 still certifies termination, so an unranked silent cycle is never
treated as terminating.

**Restriction.** The silent entry prefix must reach a visible block on every
path. A pure branch of the prefix that chooses an ordered exit is excluded,
because the SSA converse needs an entry jump to a visible row.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

variable (V K : Type w) (F : Type) [DecidableEq V] [DecidableEq K] {α : Type}

/-- **A source with ranked silent rows, possibly entered silently.** -/
structure SilentEntrySource (source : CFG V K F) (regs : List (V × Ty α)) (p : V) (rank : K → Nat)
    (E : K → Bool) extends ArgsShape V K F source regs p where
  hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true
  hrank : ∀ item ∈ source.blocks, item.2.body.callFree = true → ∀ ℓ ∈ item.2.body.targets,
    ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true → rank ℓ < rank item.1
  hE : ∀ item ∈ source.blocks, E item.1 = true → item.2.body.callFree = true ∧
    (∀ ℓ ∈ item.2.body.targets, ∃ item' ∈ source.blocks, item'.1 = ℓ) ∧
    ∀ ℓ ∈ item.2.body.targets, ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true → E ℓ = true
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel (.var p))
  hlookup : source.blocks.lookup entryLabel = some entryBlock
  hentryE : ∀ item ∈ source.blocks, item.1 = entryLabel → item.2.body.callFree = true → E entryLabel = true

end Silmaril.Isotope.Bridge.NamedFlat
