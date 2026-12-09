module

public import Silmaril.X86.Body.Thms
public import Silmaril.Elf.LeafBundle.Canonical.Checks
public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Defs

/-! Body comparisons: `sqlite3_setlk_timeout` (GCC vs Clang, different bytes, same canonical IR)
and the diagnostic-predicates CLZ functions (GCC vs Clang, identical bytes, syntactic only).

## Checker workflow

1. Call `decide +kernel` (or use `body_eq_check`) to close a `checkView view f g = true` goal.
2. Apply `checkView_iff.mp` to obtain a `SharesView view f g` witness.
3. Apply `canonical_sound` or `canonical_contract` to lift to observed return equivalence.

The `body_eq_check` tactic fuses steps 1 and 2.  Two failed projections produce
`checkView = false`; no witness can be drawn from them. -/

@[expose] public section

namespace Silmaril.Elf.Body.Checks

open Silmaril.X86.Body
open Silmaril.X86.PureLeaf (FunctionObject)
open Silmaril.X86.PureLeaf.Canonical (inputs)
open Silmaril.Elf.LeafBundle.Canonical.Checks (slice)
open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates

/-! ## First pair: `sqlite3_setlk_timeout` — different bytes, same canonical IR

GCC 14.2 and Clang 19.1.7 emit different bytes and different relative listings
for `sqlite3_setlk_timeout`.  Both objects validate to the same canonical i32
expression.  `canonical_sound` lifts this to equal projected return contracts. -/

def gcc : FunctionObject := (slice .gcc).functionObject
def clang : FunctionObject := (slice .clang).functionObject

/-- Kernel-checked: the canonical validator produces the same expression for both
objects.  `checkView_iff.mp` extracts the shared-view witness from this Boolean. -/
theorem timeout_checked :
    checkView (canonicalView [.second]) gcc clang = true := by decide +kernel

/-- Use the `body_eq_check` tactic to obtain the shared-view witness directly. -/
theorem timeout_shares :
    SharesView (canonicalView [.second]) gcc clang := by body_eq_check

/-- Compare the two exact objects at independently mapped calls with the same
canonical input values.  Each `Entry` carries its own ABI mapping, entry RIP and
readable SysV return slot. -/
theorem timeout_equiv {Input : Type*} (left : Input → Entry gcc) (right : Input → Entry clang)
    (matched : ∀ i, inputs (left i).initial.core = inputs (right i).initial.core) :
    contract left observeResult = contract right observeResult :=
  canonical_sound timeout_shares left right matched

/-- The two function bodies differ: this is a genuinely cross-compiler comparison. -/
theorem timeout_bodies_differ : gcc.body ≠ clang.body := by decide +kernel

/-- Distinct bytes decode to distinct origin-zero listings; `relativeListing`
equality does not transfer between these two objects. -/
theorem timeout_listing_mismatch :
    checkView relativeListing gcc.entryRegion clang.entryRegion = false := by decide +kernel

/-! ## Second pair: CLZ — identical bytes, `Ext.decode` does not reach BSR

Both GCC (at `0x19350`) and Clang (at `0x1ee70`) emit
`BSR RAX, RDI; XOR EAX, 0x3f; RET` — 8 identical bytes at different ELF addresses.

BSR (`REX.W + 0F BD /r`) belongs to `Ext9.New`; it is absent from `Ext.Instr`.
`Ext.decode` returns `none` for the byte sequence, so `Body.relativeListing`
(which calls `Ext.decode`) returns `none` for the CLZ body.  Canonical
validation also fails: `validate` hits `.error .decode` before
`lowerInstruction` runs.

The strongest syntactic check available here is byte equality.
`(fun f => some f.entryRegion.bytes)` always returns `some`, so
`checkView (fun f => some f.entryRegion.bytes)` succeeds and `body_eq_check`
closes the `SharesView` goal.  `canonical_sound` and
`bytes_eq_of_relativeListing` are unavailable; use independent per-body
correctness certificates (`SqliteDiagnosticPredicates.Thms`: `ClzCorrect`) for
semantic claims. -/

def clzGcc : FunctionObject := clzGccObject
def clzClang : FunctionObject := clzClangObject

/-- Kernel-checked: the two CLZ objects carry identical bytes.
`(fun f => some f.entryRegion.bytes)` always returns `some`, so both sides
succeed and `checkView` compares the two lists. -/
theorem clz_bytes_checked :
    checkView (fun f => some f.entryRegion.bytes) clzGcc clzClang = true := by decide +kernel

/-- `body_eq_check` closes the byte-equality witness for the CLZ pair. -/
theorem clz_bytes_shares :
    SharesView (fun f => some f.entryRegion.bytes) clzGcc clzClang := by body_eq_check

/-- Direct byte equality of the two CLZ objects. -/
theorem clz_bytes_eq : clzGcc.entryRegion.bytes = clzClang.entryRegion.bytes := by decide +kernel

/-- BSR (`REX.W + 0F BD /r`) is not in `Ext.Instr`; `Ext.decode` returns `none`,
so `relativeListing` cannot decode the CLZ body. -/
theorem clz_listing_undecoded : relativeListing clzGcc.entryRegion = none := by decide +kernel

/-- `checkView relativeListing` returns `false` when neither decode succeeds.
No shared-listing witness can be drawn from two failed checks. -/
theorem clz_listing_check_false :
    checkView relativeListing clzGcc.entryRegion clzClang.entryRegion = false := by decide +kernel

/-- `canonicalView` returns `none`: `validate` hits `.error .decode` before
`lowerInstruction` runs, so there is no `RegisterOp` rejection to report. -/
theorem clz_canonical_none_gcc : canonicalView [.first] clzGcc = none := by decide +kernel

/-- Same for the Clang object: `canonicalView` returns `none`. -/
theorem clz_canonical_none_clang : canonicalView [.first] clzClang = none := by decide +kernel

/-- `checkView (canonicalView ·)` returns `false` when both projections are `none`.
No shared-view witness can be derived from two failed checks. -/
theorem clz_canonical_check_false :
    checkView (canonicalView [.first]) clzGcc clzClang = false := by decide +kernel

/-! ## Negative and diagnostic examples

Demonstrates unsupported decode, corrupted bytes and rebasing.
All reductions are kernel-checked. -/

/-- A single-byte `0x0f` prefix (incomplete two-byte opcode) cannot be decoded. -/
def incomplete : FunctionObject := ⟨⟨0x1000, [0x0f]⟩, 0, .sysv64, []⟩

/-- An incomplete body cannot be canonically validated. -/
theorem incomplete_decode_none : canonicalView [.second] incomplete = none := rfl

/-- `checkView` returns `false` when the input cannot be decoded — even when
compared with itself.  The checker requires a successful projection on both sides. -/
theorem incomplete_self_check_false :
    checkView (canonicalView [.second]) incomplete incomplete = false := rfl

/-- An incomplete body also yields no origin-zero relative listing. -/
theorem incomplete_listing_false :
    checkView relativeListing incomplete.entryRegion incomplete.entryRegion = false := rfl

/-- A rebased copy has a different placed extent but an equal normalized listing.
The original type carries the ABI, entry-offset and relocation checks for
execution claims; the region suffices for static listing comparison. -/
def rebased : FunctionObject :=
  { gcc with region := { gcc.region with base := gcc.region.base + 16 } }

theorem rebased_listing_eq_placed_differ :
    gcc.entryRegion ≠ rebased.entryRegion ∧
    checkView relativeListing gcc.entryRegion rebased.entryRegion = true := by decide +kernel

/-- Changing one immediate preserves decoding and even canonical validation,
but breaks canonical equality: the resulting IR differs from `timeoutIR`. -/
def changed : FunctionObject :=
  { clang with region := { clang.region with bytes := clang.body.set 6 24 } }

theorem changed_decodes_but_differs :
    (canonicalView [.second] changed).isSome = true ∧
    checkView (canonicalView [.second]) gcc changed = false := by decide +kernel

end Silmaril.Elf.Body.Checks

#print axioms Silmaril.X86.Body.bytes_eq_of_relativeListing
#print axioms Silmaril.X86.Body.sup_sound
#print axioms Silmaril.X86.Body.Contract.refinement_comp_le
#print axioms Silmaril.X86.Body.Entry.observations_nonempty
#print axioms Silmaril.Elf.Body.Checks.timeout_equiv
#print axioms Silmaril.Elf.Body.Checks.clz_bytes_eq
