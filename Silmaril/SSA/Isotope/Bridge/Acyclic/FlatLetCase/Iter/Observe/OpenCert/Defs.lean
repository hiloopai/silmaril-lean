module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenRow.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Defs

/-! # Certified open flat graphs

An **open certified graph** (`OCertGraph α Φ β D`) is a typed flat graph
whose read-only captures are typed by `β`. It has:
- an open row certificate (`ORowChain`) for every row, whose code is the
  row's block, with one-request segments and enumeration intermediates;
- enumeration row types;
- an entry that jumps to a row with an operation-free argument, which may
  read the captures.

`pending` sums the depths of the rows.

**Specialization** (`OCertGraph.spec hβ ρ`). For a closed valuation `ρ` of
enumeration captures, this is the closed certified graph (#8095) on
`g.bsubst (valσ β ρ)`:
- every row certificate is specialized (`ORowChain.spec`);
- the typing witness is `Witness.bsubst`;
- the entry argument is substituted.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)

variable (α Φ : Type) [HasTy Φ (Ty α)] {c : Nat} (β : BoundCtx (Ty α) c) {exits : Nat} (D : Fin exits → Ty α)

/-- **A certified open flat graph** over read-only captures `β`. -/
structure OCertGraph where
  /-- Rows are `0, …, n`. -/
  n : Nat
  R : Fin (n + 1) → Ty α
  g : FiniteCFG Φ (n + 1) exits c
  w : Witness g β R D
  /-- The open row certificates. -/
  chain : ∀ j, ORowChain Φ β R D (R j)
  block : ∀ j, g.block j = (chain j).code
  one : ∀ j, (chain j).OneRequest
  enum : ∀ j, (chain j).Enum
  rowEnum : ∀ j, IsEnum (R j)
  /-- The entry jumps to a row with an operation-free argument. -/
  entryRow : Fin (n + 1)
  entryArg : LetCase.LocallyNameless.Tm Empty Φ c
  hentry : g.entry = .br (Fin.castAdd exits entryRow) entryArg
  da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β entryArg (R entryRow)
  hfa : opFree entryArg = true

variable {α Φ β D}

namespace OCertGraph

/-- **The pending inline splits.** -/
def pending (O : OCertGraph α Φ β D) : Nat := ∑ j, (O.chain j).mids.length

/-- **Specialize at a valuation of enumeration captures.** -/
def spec (O : OCertGraph α Φ β D) (hβ : ∀ i, IsEnum (β.get i)) (ρ : BoundEnv (CVal α Φ) β) :
    CertGraph α Φ D where
  n := O.n
  R := O.R
  g := O.g.bsubst (valσ β ρ)
  w := O.w.bsubst (valDS β hβ ρ)
  chain j := (O.chain j).spec (valDS β hβ ρ)
  block j := by
    rw [ORowChain.spec_code', ← O.block j]
    rfl
  one j := ORowChain.spec_oneRequest' _ (opFree_valσ β ρ) _ (O.one j)
  enum j := ORowChain.spec_enum' _ _ (O.enum j)
  rowEnum := O.rowEnum
  entryRow := O.entryRow
  entryArg := O.entryArg.bsubst (valσ β ρ)
  hentry := by simp [FiniteCFG.bsubst, O.hentry, Flat.bsubst]
  da := O.da.bsubst (valDS β hβ ρ)
  hfa := opFree_bsubst' (opFree_valσ β ρ) _ O.hfa

end OCertGraph

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
