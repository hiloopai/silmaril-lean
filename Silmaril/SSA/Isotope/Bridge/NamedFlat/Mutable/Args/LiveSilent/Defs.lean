module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Defs

/-! # Selected live-outs with ranked silent rows

**The source witness** (`LiveSilentSource source regs p rank E names`).
#8357's `SilentExitSource` fragment, stated on the source, with the register
layout read off the live-out table `attach names source`:
- every block is one visible request followed by a call-free rest, or is
  silent (call-free);
- silent blocks are ranked: a silent block jumps to silent blocks of strictly
  smaller rank only (no silent cycles);
- the entry `br L p` carries the external argument `p`. The entry rows `E`
  (`L` if it is silent) are call-free and closed under silent targets. They
  may jump to visible blocks or straight to ordered exits;
- one shared formal `p`;
- the register support of the live-out table without `p` is exactly `regs`,
  pairwise distinct. The live-out reads count: a selected register that the
  source only writes is still an input of the live-out table.

The exits observe their selections through #8322's `LiveOut.attach`: exit
`br k v` becomes `br k (v, (x₁, (…, (xₘ, ()))))`. A silent row that exits
also carries the reads.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

variable (V K : Type w) (F : Type) [DecidableEq V] [DecidableEq K] {α : Type}

/-- **A source with ranked silent rows, a silent entry that may exit
immediately, and selected live-outs.** -/
structure LiveSilentSource (source : CFG V K F) (regs : List (V × Ty α)) (p : V) (rank : K → Nat) (E : K → Bool)
    (names : K → List V) where
  hparam : ∀ item ∈ source.blocks, item.2.param = p
  hregs : (CFG.Cyclic.Versioning.registers (CFG.Cyclic.LiveOut.attach names source)).filter
    (fun reg => decide (reg ≠ p)) = regs.map Prod.fst
  hnodup : (regs.map Prod.fst).Nodup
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
