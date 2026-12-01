module

public import Silmaril.X86.Body.Thms
public import Silmaril.Elf.LeafBundle.Canonical.Checks

/-! Body comparisons on the pinned SQLite 3.54.1 timeout receipts. -/

@[expose] public section

namespace Silmaril.Elf.Body.Checks

open Silmaril.X86.Body
open Silmaril.X86.PureLeaf (FunctionObject)
open Silmaril.X86.PureLeaf.Canonical (inputs)
open Silmaril.Elf.LeafBundle.Canonical.Checks (slice)

def gcc : FunctionObject := (slice .gcc).functionObject
def clang : FunctionObject := (slice .clang).functionObject

theorem timeout_checked :
    checkView (canonicalView [.second]) gcc clang = true := by decide +kernel

/-- Compare the two exact objects at independently mapped calls with the same
canonical input values. -/
theorem timeout_equiv {Input : Type*} (left : Input → Entry gcc) (right : Input → Entry clang)
    (matched : ∀ i, inputs (left i).initial.core = inputs (right i).initial.core) :
    contract left observeResult = contract right observeResult :=
  canonical_sound (checkView_iff.mp timeout_checked) left right matched

example : gcc.body ≠ clang.body := by decide +kernel

example : checkView relativeListing gcc.entryRegion clang.entryRegion = false := by decide +kernel

private def rebased : FunctionObject :=
  { gcc with region := { gcc.region with base := gcc.region.base + 16 } }

example : gcc.entryRegion ≠ rebased.entryRegion ∧
    checkView relativeListing gcc.entryRegion rebased.entryRegion = true := by decide +kernel

private def incomplete : FunctionObject := ⟨⟨0x1000, [0x0f]⟩, 0, .sysv64, []⟩

example : canonicalView [.second] incomplete = none := rfl

example : checkView (canonicalView [.second]) incomplete incomplete = false := rfl

example : checkView relativeListing incomplete.entryRegion incomplete.entryRegion = false := rfl

/-- Changing one immediate preserves decoding but breaks canonical equality. -/
private def changed : FunctionObject :=
  { clang with region := { clang.region with bytes := clang.body.set 6 24 } }

example : (canonicalView [.second] changed).isSome = true ∧
    checkView (canonicalView [.second]) gcc changed = false := by decide +kernel

end Silmaril.Elf.Body.Checks

#print axioms Silmaril.X86.Body.bytes_eq_of_relativeListing
#print axioms Silmaril.X86.Body.sup_sound
#print axioms Silmaril.X86.Body.Contract.refinement_comp_le
#print axioms Silmaril.X86.Body.Entry.observations_nonempty
#print axioms Silmaril.Elf.Body.Checks.timeout_equiv
