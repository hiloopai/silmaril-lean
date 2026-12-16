module

import Silmaril.Prelude.CEnum.Examples
import Silmaril.Prelude.CEnum.Derive

/-! Linux negative errno results, aliases and reordered closed vocabularies. -/

namespace Silmaril.CEnum.FiniteTests
open Examples

@[c_enum Int32 (again = -11, ok = 0, interrupted = -4)]
private inductive Status where | ok | interrupted | again

@[c_enum Int8 (retry = -11, success = 0, intr = -4) tags = Kind]
inductive Compact where | retry | success | intr

example : declaredCodes Status = [0, -4, -11] := by decide +kernel
theorem statusCodes : sortedCodes Status = [-11, -4, 0] :=
  sortedCodes_eq_of_perm _ (by decide) (by decide +kernel)
theorem compactCodes : sortedCodes Compact = [-11, -4, 0] :=
  sortedCodes_eq_of_perm _ (by decide) (by decide +kernel)

theorem same : sortedCodes Status = sortedCodes Compact := statusCodes.trans compactCodes.symm

example : rename same Status.again = Compact.retry := by
  apply intCode_injective
  exact intCode_rename same Status.again
example (x : Status) : rename same.symm (rename same x) = x := rename_back _ _
example : variant Status.again ≠ variant Compact.retry := by decide +kernel
example : nameAt Status (variant Status.again) ≠ nameAt Compact (variant Compact.retry) :=
  by decide +kernel
example : Code Status = Int32 ∧ Code Compact = Int8 := ⟨rfl, rfl⟩
example : decodeInt? Compact (-11) = some Compact.retry := rfl
example : decodeInt? Compact 245 = none := rfl
example : indexInt? Status (-4) = some (1 : Fin 3) := rfl
example : indexInt? Status 1 = none := rfl
example : indexInt? Wide 18446744073709551615 = some (0 : Fin 1) := rfl
example : indexInt? Wide (-1) = none := rfl
example : fromIndex Status (2 : Fin 3) = valueAt Status (2 : Fin 3) := fromIndex_eq_valueAt _

-- Linux gives EWOULDBLOCK and EAGAIN the same number. An alias source
-- can project to a closed tag without being bijective itself.
inductive Alias where | ok | interrupted | again | wouldBlock

def canonical : Alias → Status
  | .ok => .ok
  | .interrupted => .interrupted
  | .again | .wouldBlock => .again

instance : CEnum Alias := pullback Status.instCEnum canonical
instance : Ordinal Alias := Ordinal.pullback canonical

example : intCode Alias.wouldBlock = intCode Alias.again := rfl
example : sortedCodes Alias = sortedCodes Status := rfl
example : ¬Nonempty (Finite Alias) := by
  rintro ⟨h⟩
  have e := (h.restore_project Alias.again).symm.trans (h.restore_project Alias.wouldBlock)
  cases e

#check_failure (inferInstance : Finite Alias)
#check_failure (inferInstance : Finite (Step Empty))
#check_failure (inferInstance : Finite (Open Wide))
#check_failure (inferInstance : Finite (CFlags.Set OpenFlag))
#check_failure Step.VariantTag
#check_failure Step.VariantFamily

example : Status.VariantTag := .interrupted
example : Status.VariantFamily = Variants Status := rfl
example : Step.Tag.VariantTag := .row
example : Finite Step.Tag := inferInstance
example : Finite (Closed (Step Empty)) := inferInstance
example : (fromIndex (Closed (Step Empty)) (0 : Fin 2)).val = (100 : Int32) := rfl

-- Reuse the nominal type even if its public spelling is customized.
example : Compact.Kind = Compact := rfl
#check_failure Compact.VariantTag
def retry? : Compact.Kind → Bool
  | Compact.Kind.retry => true
  | _ => false
example : retry? Compact.retry = true := rfl

open ValueFamily

def labelAt {Fam : Type} [FamilyClass Fam] [OrderedFamilyClass Fam] [LabelsFamilyClass Fam]
    (F : Fam) (i : Fin (Ordered.count F)) : Option String :=
  label? F (fromFin F i)

example : labelAt Status.VariantFamily (2 : Fin 3) = some "again" := rfl
example (F : Descriptor Status "enum") : Coproduct Status F := inferInstance
example : Family Status.VariantFamily := inferInstance
example : Coproduct Status Status.VariantFamily := inferInstance
example : LawfulTag Compact Compact.VariantFamily := inferInstance
example : UniqueLabels Compact.VariantFamily := Compact.variantLabels.2
example : UniqueLabels Step.Tag.VariantFamily := Step.Tag.variantLabels.2
example : Named Compact.VariantFamily := variants_named Compact
example : position? Compact.VariantFamily Compact.intr = some 2 := rfl
example : label? Status.VariantFamily Status.again = some "again" := rfl
example : getTag Status.VariantFamily Status.again = Status.VariantTag.again := rfl
example : (injectVariant Status.VariantFamily Status.ok () : Status) = Status.ok := rfl
-- Compile actual consumers as well as checking kernel reduction. An equality
-- dictionary for a private associated tag used to fail Lean's compiler.
def isOk (x : Status) := CheckTag.check (F := Status.VariantFamily) Status.ok x
def retryArm (x : Compact) : Option Unit :=
  KnownArm.recover? (F := Compact.VariantFamily) Compact.retry x

example : isOk Status.again = false := rfl
example : retryArm Compact.retry = some () := rfl
example : retryArm Compact.intr = none := rfl
example : Coproduct Step.Tag Step.Tag.VariantFamily := inferInstance
example : Coproduct (Closed (Step Empty)) (Variants (Closed (Step Empty))) := inferInstance

#check_failure (inferInstance : DecidableEq Status)
#check_failure (inferInstance : Family (Variants Alias))
#check_failure (inferInstance : Family (Variants (Step Nat)))
#check_failure (inferInstance : Family (Variants (Open Wide)))
#check_failure (inferInstance : Family (Variants (CFlags.Set OpenFlag)))
#check_failure (inferInstance : Union (Step Nat) Step.Tag.VariantFamily)

@[c_enum Int8 (high = -128, low = 1) flags tags = Bit]
inductive Bits where | low | high

example : CFlags Bits := inferInstance
example : intCode Bits.Bit.high = -128 := rfl
example : label? Bits.VariantFamily Bits.Bit.high = some "high" := rfl
example : UniqueLabels Bits.VariantFamily := Bits.variantLabels.2

-- A different family can attach information to the very same nominal tags.
inductive Details : Type
instance : Family Details := ⟨Status.VariantTag, fun _ => String⟩
example : El Details Status.again = String := rfl
example : El Status.VariantFamily Status.again = Unit := rfl
#check_failure (inferInstance : Union Status Details)

end Silmaril.CEnum.FiniteTests
