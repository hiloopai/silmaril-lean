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

/-! ## Second pair: CLZ — identical bytes, syntactic comparison only

Both GCC (at `0x19350`) and Clang (at `0x1ee70`) emit
`BSR RAX, RDI; XOR EAX, 0x3f; RET` — 8 identical bytes at different ELF addresses.
The canonical validator rejects BSR as an unsupported instruction
(`Ext.Instr.ext (.new (.bsr .q .rax (.reg .rdi)))` has no matching `RegisterOp`),
so `canonicalView` returns `none` for both.

The comparison is kept at the normalized-listing level: `checkView relativeListing`
succeeds because origin-zero decode is determined by bytes alone.

The per-body correctness proofs (`SqliteDiagnosticPredicates.Thms`:
`clzGcc_validates`, `clzClang_validates`) establish independent machine-level
semantics using the `ClzCorrect` contract.  Semantic equivalence for the identical
bytes follows from `bytes_eq_of_relativeListing`. -/

def clzGcc : FunctionObject := clzGccObject
def clzClang : FunctionObject := clzClangObject

/-- Kernel-checked: origin-zero listings agree (identical bytes at different addresses). -/
theorem clz_listing_checked :
    checkView relativeListing clzGcc.entryRegion clzClang.entryRegion = true := by decide +kernel

/-- Use `body_eq_check` to obtain the shared-listing witness directly. -/
theorem clz_listing_shares :
    SharesView relativeListing clzGcc.entryRegion clzClang.entryRegion := by body_eq_check

/-- Byte equality follows from the listing witness; `bytes_eq_of_relativeListing`
recovers exact equality because `relativeListing` encodes all bytes. -/
theorem clz_bytes_eq : clzGcc.entryRegion.bytes = clzClang.entryRegion.bytes :=
  bytes_eq_of_relativeListing clz_listing_shares

/-- BSR has no `RegisterOp` in the canonical i32 profile; `canonicalView` returns
`none` with an `unsupportedInstruction` rejection for the GCC object. -/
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
private def incomplete : FunctionObject := ⟨⟨0x1000, [0x0f]⟩, 0, .sysv64, []⟩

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
private def rebased : FunctionObject :=
  { gcc with region := { gcc.region with base := gcc.region.base + 16 } }

theorem rebased_listing_eq_placed_differ :
    gcc.entryRegion ≠ rebased.entryRegion ∧
    checkView relativeListing gcc.entryRegion rebased.entryRegion = true := by decide +kernel

/-- Changing one immediate preserves decoding and even canonical validation,
but breaks canonical equality: the resulting IR differs from `timeoutIR`. -/
private def changed : FunctionObject :=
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
