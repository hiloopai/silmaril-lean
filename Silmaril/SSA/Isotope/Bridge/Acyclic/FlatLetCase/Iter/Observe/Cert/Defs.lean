module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Thms
public import Mathlib.Algebra.BigOperators.Fin

/-! # Certified multi-row flat graphs

**A row certificate** is a typed `RowChain` of one-request segments whose
inlined code is the row's block. Its *depth* is `c.mids.length`, the number
of pending inline splits:
- a one-request block (`.last`) has depth `0`;
- an inlined first segment over a certified tail (`.cons`) has the tail's
  depth plus one.

**A certified graph** (`CertGraph`) is a closed typed flat graph with:
- a certificate for every row, with one-request segments and enumeration
  intermediates;
- enumeration row types;
- an entry jumping to a row with an operation-free argument.

`pending` sums the depths over all rows.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable (α Φ : Type) [HasTy Φ (Ty α)] {exits : Nat} (D : Fin exits → Ty α)

/-- **A certified closed flat graph**: every row is a certified chain of
one-request segments. -/
structure CertGraph where
  /-- Rows are `0, …, n`. -/
  n : Nat
  R : Fin (n + 1) → Ty α
  g : FiniteCFG Φ (n + 1) exits 0
  w : Witness g BoundCtx.nil R D
  /-- The row certificates. -/
  chain : ∀ j, RowChain Φ R D (R j)
  block : ∀ j, g.block j = (chain j).code
  one : ∀ j, (chain j).OneRequest
  enum : ∀ j, (chain j).Enum
  rowEnum : ∀ j, IsEnum (R j)
  /-- The entry jumps to a row with an operation-free argument. -/
  entryRow : Fin (n + 1)
  entryArg : LetCase.LocallyNameless.Tm Empty Φ 0
  hentry : g.entry = .br (Fin.castAdd exits entryRow) entryArg
  da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil entryArg (R entryRow)
  hfa : opFree entryArg = true

variable {α Φ D}

/-- **The pending inline splits**: the sum of the row depths. -/
def CertGraph.pending (C : CertGraph α Φ D) : Nat := ∑ j, (C.chain j).mids.length

namespace CertGraph

open SSA.FiniteSum (append)

/-- **Transport along a row permutation.** -/
def permute (C : CertGraph α Φ D) (π : Equiv.Perm (Fin (C.n + 1))) : CertGraph α Φ D where
  n := C.n
  R := fun k => C.R (π k)
  g := C.g.permute π
  w := C.w.permute π
  chain k := (C.chain (π k)).relabel π
  block k := by
    simp only [FiniteCFG.permute, C.block, RowChain.code_relabel']
  one k := (RowChain.oneRequest_relabel' π _ (C.one _)).1
  enum k := (RowChain.oneRequest_relabel' π _ (C.one _)).2 (C.enum _)
  rowEnum k := C.rowEnum _
  entryRow := π.symm C.entryRow
  entryArg := C.entryArg
  hentry := by
    simp [FiniteCFG.permute, C.hentry, Flat.relabel, relabelLabel]
  da := castLD (by simp) C.da
  hfa := C.hfa

/-- **The progress step at row `0`**: reify one pending split. -/
def step (C : CertGraph α Φ D) {M : Ty α} {s : Flat Φ (1 + exits) 1}
    (ws : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (C.R 0)) s)
    (rest : RowChain Φ C.R D M) (hc : C.chain 0 = .cons M ws rest) : CertGraph α Φ D where
  n := C.n + 1
  R := uninlineRows C.R M
  g := C.g.uninline0 s rest.code
  w := Witness.uninline0 C.w ws rest.codeW (uninlineRows C.R M) (uninlineRows_castSucc C.R M) (uninlineRows_last C.R M)
  chain := uninlineChain C.chain ws rest
  block := uninlineChain_code' C.block ws rest
  one := uninlineChain_oneRequest' C.one ws rest hc
  enum := uninlineChain_enum' C.enum ws rest hc
  rowEnum := uninlineRows_enum' C.rowEnum C.enum ws rest hc
  entryRow := C.entryRow.castSucc
  entryArg := C.entryArg
  hentry := by
    simp [FiniteCFG.uninline0, C.hentry, Flat.reindex, reindexLabel]
  da := castLD (uninlineRows_castSucc C.R M C.entryRow).symm C.da
  hfa := C.hfa

end CertGraph

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
