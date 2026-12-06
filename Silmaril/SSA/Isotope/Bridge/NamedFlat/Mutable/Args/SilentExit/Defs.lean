module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Defs

/-! # A ranked silent entry that may exit immediately

#8344's `SilentEntrySource` requires the silent entry prefix to jump only to
block labels. Here an entry row may also jump to an ordered exit, so a pure
branch of the prefix can choose an immediate exit with its payload.

**Entry rows** (`E`). Every block labelled in `E` is call-free and reaches
silent blocks only inside `E`. If the entry label's block is silent, its
label is in `E`. The ranking still certifies termination, so an unranked
silent cycle is never treated as terminating.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

variable (V K : Type w) (F : Type) [DecidableEq V] [DecidableEq K] {α : Type}

/-- **A source with ranked silent rows, entered silently, possibly exiting
at once.** -/
structure SilentExitSource (source : CFG V K F) (regs : List (V × Ty α)) (p : V) (rank : K → Nat)
    (E : K → Bool) extends ArgsShape V K F source regs p where
  hrow : ∀ item ∈ source.blocks, item.2.body.oneRequest = true ∨ item.2.body.callFree = true
  hrank : ∀ item ∈ source.blocks, item.2.body.callFree = true → ∀ ℓ ∈ item.2.body.targets,
    ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true → rank ℓ < rank item.1
  hE : ∀ item ∈ source.blocks, E item.1 = true → item.2.body.callFree = true ∧
    ∀ ℓ ∈ item.2.body.targets, ∀ item' ∈ source.blocks, item'.1 = ℓ → item'.2.body.callFree = true → E ℓ = true
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel (.var p))
  hlookup : source.blocks.lookup entryLabel = some entryBlock
  hentryE : ∀ item ∈ source.blocks, item.1 = entryLabel → item.2.body.callFree = true → E entryLabel = true

end Silmaril.Isotope.Bridge.NamedFlat
