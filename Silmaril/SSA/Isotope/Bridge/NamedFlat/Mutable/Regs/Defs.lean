module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Norm.Defs

/-! # Several internal writable registers

`regs = [(r₁, T₁), …, (rₖ, Tₖ)]` is a fixed ordered register layout with
declared types.

**The source witness** (`RegsSource source regs`). Its layout assumptions
are explicit:
- every block is one visible request followed by a call-free rest;
- the versioner's register support (the syntactic free reads) is exactly
  `[r₁, …, rₖ]`, in this order;
- the registers are pairwise distinct;
- no block parameter is a register;
- the entry is `br L ()` to a block label.

So every packet carries all `k` registers, in layout order, and each versioned
row has parameter type `unit × (T₁ × (… × (Tₖ × unit)))` (`regRowTy`).

**Typing** (`regsTypedD`). Each block types under its definitely initialized
registers (`regsCtx`): the argument `p : unit` and every `rᵢ : Tᵢ`.
- Writes and injections are checked against the declarations
  (`regsDecl`): the registers at their types, then explicit annotations.
- Jumps to blocks carry `()` and the packet of all current register values
  (`packJump`), including registers this block does not write.
- Exits carry their payloads.

**The entry argument** (`capPack`). The packet of the captured initial
values, `((), (bv 0, (… , (bv (k-1), ()))))`, in layout order.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (regRowTy)
open SSA.FiniteSum (append)

universe w

section Source

variable (V K : Type w) (F : Type) [DecidableEq V] [DecidableEq K] {α : Type}

/-- **A source with several internal registers**, layout assumptions explicit. -/
structure RegsSource (source : CFG V K F) (regs : List (V × Ty α)) where
  hone : source.oneRequestBlocks = true
  hregs : CFG.Cyclic.Versioning.registers source = regs.map Prod.fst
  hnodup : (regs.map Prod.fst).Nodup
  hparam : ∀ item ∈ source.blocks, item.2.param ∉ regs.map Prod.fst
  entryLabel : K
  entryBlock : CFG.Block V K F
  hentry : source.entry = .term (.br entryLabel .unit)
  hlookup : source.blocks.lookup entryLabel = some entryBlock

end Source

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

/-- Registers at block entry: the argument `p : unit` and every register at
its type. -/
def regsCtx (p : V) (regs : List (V × Ty α)) : TyCtx V α :=
  TyCtx.set (fun x => regs.lookup x) p .unit

/-- Declared types: the registers, then explicit annotations. -/
def regsDecl (regs : List (V × Ty α)) (ann : V → Option (Ty α)) : V → Option (Ty α) :=
  fun x => (regs.lookup x).or (ann x)

/-- Label types read off the versioned numbering. -/
def regsLabelTy (source : CFG V K Φ) (exits : List K) (regs : List (V × Ty α))
    (D : Fin exits.length → Ty α) (ℓ : K) : Option (Ty α) :=
  (labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits ℓ).map
    (append (fun _ => regRowTy (regs.map Prod.snd)) D)

/-- **A typed block with several registers.** -/
def regsBlockTypedD (source : CFG V K Φ) (exits : List K) (regs : List (V × Ty α))
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) (b : CFG.Block V K Φ) : Bool :=
  bodyTypedD (regsDecl regs ann)
    (packJump (CFG.Cyclic.Versioning.destinations source) (regsLabelTy source exits regs D))
    (regsCtx b.param regs) b.body

/-- Every block of the source is typed. -/
def regsTypedD (source : CFG V K Φ) (exits : List K) (regs : List (V × Ty α))
    (D : Fin exits.length → Ty α) (ann : V → Option (Ty α)) : Bool :=
  source.blocks.all fun item => regsBlockTypedD source exits regs D ann item.2

/-- The captures' context: the register types in layout order. -/
abbrev regsβ (regs : List (V × Ty α)) : BoundCtx (Ty α) (regs.map Prod.fst).length :=
  BoundCtx.ofFin fun i : Fin (regs.map Prod.fst).length => (regs.map Prod.snd)[i.val]'(by simpa using i.isLt)

/-- The packet of capture slots `off, …, off + len - 1`. -/
def capPack {m : Nat} : (off len : Nat) → off + len ≤ m → LetCase.LocallyNameless.Tm Empty Φ m
  | _, 0, _ => .unit
  | off, len + 1, h => .pair (.bv ⟨off, by omega⟩) (capPack (off + 1) len (by omega))

end Silmaril.Isotope.Bridge.NamedFlat
