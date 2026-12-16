module

public import Silmaril.Prelude.CEnum.Thms
import Silmaril.Prelude.CEnum.Derive
meta import Silmaril.Prelude.CEnum.Thms

/-! C discriminants and flag sets without byte codecs. -/

@[expose] public section
namespace Silmaril.CEnum.Examples

universe u

/-- The two successful sqlite3_step outcomes. The caller supplies row data. -/
@[c_enum Int32 (done = 101, row = 100)]
inductive Step (α : Type u) where
  | row (data : α)
  | done

example {α : Type u} (s : Step α) : (s : Step.Tag) = project s := rfl
example {α : Type u} (s : Step α) : (s : Int32) = flatten s := rfl
example {α : Type u} (s : Step α) : flatten (s : Step.Tag) = flatten s := rfl
example : flatten (Step.row "abc") = flatten (Step.row "xyz") := rfl
example : Step.Tag.done ≠ Step.Tag.row := by intro h; cases h
example : decode (T := Step Empty) (100 : Int32) = some Step.Tag.row := by decide
example : decode (T := Step String) (1 : Int32) = none := rfl
example : CLayout.HasType.ty Step.Tag = .leaf .int := rfl
example : CLayout.HasType.ty (Closed (Step Empty)) = .leaf .int := rfl
#check_failure (inferInstance : CLayout.HasType (Step String))

-- A constructor index exists even for an uninhabited source arm.
example : Ordinal.count (Step Empty) = 2 := rfl
example : Ordinal.tagAt (T := Step Empty) (0 : Fin 2) = Step.Tag.row := rfl
example : variant (Step.row "abc") = (0 : Fin 2) := rfl
example : (split (Step.row "abc")).2.val = Step.row "abc" := rfl
example : index? (Step Empty) (101 : Int32) = some (1 : Fin 2) := rfl
example : (valueAt (Closed (Step Empty)) (0 : Fin 2)).val = (100 : Int32) := rfl
example : nameAt (Step Empty) (0 : Fin 2) = "row" := rfl
example (c : Closed (Step Empty)) : codeAt (Closed (Step Empty)) (variant c) = c.val :=
  (codeAt_variant c).trans (flatten_closed c)

@[c_enum Int32 (ok = 0, row = 100, done = 101)]
inductive Success where | ok | row | done
  deriving DecidableEq

@[c_enum Int32 (ok = 0, error = 1, row = 100, done = 101)]
inductive ResultCode where | ok | error | row | done
  deriving DecidableEq

theorem stepSuccess : Subset Step.Tag Success :=
  ⟨rfl, fun t => by cases t <;> decide⟩

theorem successResult : Subset Success ResultCode :=
  ⟨rfl, fun t => by cases t <;> decide⟩

local instance : Coe Step.Tag Success := ⟨stepSuccess.widen⟩
local instance : Coe Success ResultCode := ⟨successResult.widen⟩

example (s : Step.Tag) : flatten (s : Success) = flatten s := stepSuccess.encode_widen s
example (s : Step.Tag) : (s : ResultCode) = (stepSuccess.trans successResult).widen s :=
  (stepSuccess.widen_trans successResult s).symm

#guard (stepSuccess.narrow? Success.ok).isNone
#guard (stepSuccess.trans successResult).narrow? ResultCode.row == some Step.Tag.row

/-- Selected sqlite3_open_v2 flags. Other bits can pass through this vocabulary. -/
@[c_enum Int32 (readOnly = 1, readWrite = 2, create = 4, uri = 0x40) flags]
inductive OpenFlag where | readOnly | readWrite | create | uri
  deriving DecidableEq

def createDb : CFlags.Set OpenFlag := .ofList [OpenFlag.readWrite, OpenFlag.create]

-- SQLITE_OPEN_FULLMUTEX (0x10000) is deliberately outside this table.
def withMutex : CFlags.Set OpenFlag := .ofInt (0x10006 : Int32)

#guard createDb.toInt == 6
#guard createDb.contains OpenFlag.create && !createDb.contains OpenFlag.readOnly
#guard withMutex.toList == [OpenFlag.readWrite, OpenFlag.create]
#guard withMutex.unknown.toInt == 0x10000
#guard (withMutex.erase OpenFlag.create).toInt == 0x10002
#guard (withMutex.insert OpenFlag.uri).toInt == 0x10046
#guard (CFlags.Set.ofInt? (T := OpenFlag) withMutex.toInt).isNone
#guard (CFlags.Set.ofInt? (T := OpenFlag) createDb.toInt).isSome
#guard (CFlags.Set.ofInt? (T := OpenFlag) (0 : Int32)).isSome

example : CLayout.HasType.ty (CFlags.Set OpenFlag) = .leaf .int := rfl

@[c_enum Int8 (sign = -128, low = 1) flags]
inductive SignedBit where | sign | low

example : codeAt SignedBit (0 : Fin 2) = (-128 : Int8) := rfl
example : index? SignedBit (-127 : Int8) = none := rfl
example : flatten SignedBit.sign = (-128 : Int8) := rfl
#guard (CFlags.Set.ofList (T := SignedBit) [SignedBit.sign, SignedBit.low]).toInt == -127

@[c_enum UInt64 (last = 0xffffffffffffffff)]
inductive Wide where | last

example : (CLayout.storage Wide).toPair = (8, 8) := rfl
example : (CLayout.storage (Open Wide) .i386SysV).toPair = (8, 4) := rfl
example : decode (T := Wide) (0xffffffffffffffff : UInt64) = some Wide.last := rfl

/-- An indexed family of arms with an existing decoder needs no second code table. -/
example {T : Type u} {n : Nat} (variant : T → Fin n) (code : Fin n → UInt16)
    (index? : UInt16 → Option (Fin n)) (spec : ∀ c i, index? c = some i ↔ code i = c)
    (x : T) :
    letI := ofDecoder variant code index? spec
    flatten x = code (variant x) ∧ index? (flatten x) = some (variant x) :=
  ⟨rfl, @decode_flatten T (ofDecoder variant code index? spec) x⟩

end Silmaril.CEnum.Examples
