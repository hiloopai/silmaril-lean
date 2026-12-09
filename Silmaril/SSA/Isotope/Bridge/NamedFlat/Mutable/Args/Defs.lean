module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Defs

/-! # Finite block arguments with several internal registers

`regs = [(r₁, T₁), …, (rₖ, Tₖ)]` is a fixed ordered register layout. Each
label `ℓ` has an argument type `ptys ℓ`.

**The source witness** (`ArgsSource source regs p`). Its layout assumptions
are explicit:
- every block is one visible request followed by a call-free rest;
- every block's formal is the same name `p`. The versioner treats a read
  formal as a register of every other block, so a shared formal is what keeps
  the packet layout the same at every label;
- the versioner's register support without `p` is exactly `[r₁, …, rₖ]`, in
  this order. In particular `p` is not a register;
- the registers are pairwise distinct;
- the entry is `br L ()` to a block label (`ArgsSource`), or `br L p`
  (`EntrySource`).

**The external entry argument** (`EntrySource`). The entry `br L p` reads the
initial value of the shared formal `p`, an input like the initial register
values. Because `p` is the formal, the versioner keeps it out of every
packet: it is a separate input slot, independent of the registers. Any other
entry name would be a register of every block. The inputs are `p` first,
then the registers (`entryIns`).

So every packet carries the argument and all `k` registers, in layout order.
The versioned row of label `ℓ` has parameter type
`ptys ℓ × (T₁ × (… × (Tₖ × unit)))` (`argRowTy`, row types `argsR`).

**Typing** (`argsTypedD`). The block at label `ℓ` types under the argument
`p : ptys ℓ` and every register `rᵢ : Tᵢ` (`argsCtx`).
- Writes and injections are checked against the declarations
  (`regsDecl`).
- A jump `br ℓ' a` to a block carries `a : ptys ℓ'` and the packet of all
  current register values (`packJump`), including registers this block does
  not write.
- Exits carry their payloads.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (argRowTy)
open SSA.FiniteSum (append)

universe w

section Source

variable (V K : Type w) (F : Type) [DecidableEq V] [DecidableEq K] {α : Type}

/-- **The shape of a table with finite block arguments and several internal
registers**: one shared formal `p`, and the register support without `p`
equal to the fixed ordered, duplicate-free layout. `ArgsLayout` adds
one-request rows. -/
structure ArgsShape (source : CFG V K F) (regs : List (V × Ty α)) (p : V) where
  hparam : ∀ item ∈ source.blocks, item.2.param = p
  hregs : (CFG.Cyclic.Versioning.registers source).filter (fun reg => decide (reg ≠ p)) = regs.map Prod.fst
  hnodup : (regs.map Prod.fst).Nodup

/-- The shape, with one-request rows. -/
structure ArgsLayout (source : CFG V K F) (regs : List (V × Ty α)) (p : V) extends ArgsShape V K F source regs p where
  hone : source.oneRequestBlocks = true

/-- **A source with finite block arguments and several internal registers**,
entered by the fixed literal `br L ()`. -/
structure ArgsSource (source : CFG V K F) (regs : List (V × Ty α)) (p : V) extends
    ArgsLayout V K F source regs p where
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel .unit)
  hlookup : source.blocks.lookup entryLabel = some entryBlock

/-- **A source entered with an external argument**: the entry is
`br L p`, which reads the initial value of the shared formal `p`. -/
structure EntrySource (source : CFG V K F) (regs : List (V × Ty α)) (p : V) extends
    ArgsLayout V K F source regs p where
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel (.var p))
  hlookup : source.blocks.lookup entryLabel = some entryBlock

end Source

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

/-- Registers at block entry: the argument `p : P` and every register at its
type. -/
def argsCtx (p : V) (P : Ty α) (regs : List (V × Ty α)) : TyCtx V α :=
  TyCtx.set (fun x => regs.lookup x) p P

/-- The inputs of an externally entered table: the entry argument `p : P`
first, then the registers in layout order. -/
abbrev entryIns (p : V) (P : Ty α) (regs : List (V × Ty α)) : List (V × Ty α) := (p, P) :: regs

/-- The versioned row types: row `j`'s label argument type and the packet. -/
def argsR (source : CFG V K Φ) (regs : List (V × Ty α)) (ptys : K → Ty α)
    (j : Fin (CFG.Cyclic.Versioning.compile source).blocks.length) : Ty α :=
  argRowTy (ptys ((CFG.Cyclic.Versioning.compile source).blocks[j]).1) (regs.map Prod.snd)

/-- Label types read off the versioned numbering. -/
def argsLabelTy (source : CFG V K Φ) (exits : List K) (regs : List (V × Ty α)) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ℓ : K) : Option (Ty α) :=
  (labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits ℓ).map (append (argsR source regs ptys) D)

/-- **A typed block at label `ℓ`** with a finite argument and several
registers. -/
def argsBlockTypedD (source : CFG V K Φ) (exits : List K) (regs : List (V × Ty α)) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (ℓ : K) (b : CFG.Block V K Φ) : Bool :=
  bodyTypedD (regsDecl regs ann)
    (packJump (CFG.Cyclic.Versioning.destinations source) (argsLabelTy source exits regs ptys D))
    (argsCtx b.param (ptys ℓ) regs) b.body

/-- Every block of the source is typed at its label's argument type. -/
def argsTypedD (source : CFG V K Φ) (exits : List K) (regs : List (V × Ty α)) (ptys : K → Ty α)
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) : Bool :=
  source.blocks.all fun item => argsBlockTypedD source exits regs ptys D ann item.1 item.2

end Silmaril.Isotope.Bridge.NamedFlat
