module

/-! # CO-RE access syntax and relocation values

All names are NUL-free BTF byte sequences. Layout arithmetic uses naturals.
See `docs/projects/bpf/Core.md` for the Linux v6.18 profile.
-/

@[expose] public section

namespace Silmaril.Machine.BPF.Core

abbrev Symbol := List UInt8

inductive Error where
  | badType | badString | badAccess | anonymousRoot | badKind
  | tooDeep | tooLarge | unsized | badBitfield | unsupportedAccess
  | ambiguousOffset | ambiguousValue
  | badSite | badInsn | wrongOriginal | outOfRange | wrongWidth
  deriving DecidableEq, Repr

abbrev Result := Except Error

/-- Scan backwards for the last separator flanked by non-underscores. -/
def flavorPrefix? : Symbol → Option Symbol
  | [] => none
  | c :: tail =>
    match tail with
    | a :: b :: d :: e :: rest =>
      if c != 95 && a == 95 && b == 95 && d == 95 && e != 95 then
        some (e :: rest).reverse
      else flavorPrefix? tail
    | _ => none

def essential (name : Symbol) : Symbol :=
  (flavorPrefix? name.reverse).getD name

/-- Nonempty decimal indices separated by colons, in the nonnegative int32 range. -/
def parseIndices (bytes : Symbol) : Result (List Nat) := do
  let parts := bytes.splitOn 58
  if parts.length > 64 then throw .tooDeep
  parts.mapM fun digits => do
    if digits.isEmpty then throw .badAccess
    digits.foldlM (fun n d => do
      if d < 48 || d > 57 then throw .badAccess
      let next := 10 * n + (d.toNat - 48)
      if next > 0x7fffffff then throw .badAccess
      return next) 0

structure Window where
  byteOff : Nat
  byteSize : Nat
  bitSize : Nat
  deriving DecidableEq, Repr

/-- Choose the first aligned power-of-two read that covers the bitfield. -/
def bitWindow (offset bits base : Nat) : Result Window :=
  if bits == 0 || ![1, 2, 4, 8].contains base then .error .badBitfield
  else
    let start := fun sz => offset / (8 * sz) * sz
    let covers := fun sz => decide (base ≤ sz ∧ offset + bits ≤ 8 * (start sz + sz))
    match [1, 2, 4, 8].find? covers with
    | none => .error .badBitfield
    | some sz => .ok ⟨start sz, sz, bits⟩

inductive Resize where
  | pointer | unsignedInt | other
  deriving DecidableEq, Repr

/-- Size and resize category describe direct memory access for byte-offset queries. -/
structure Value where
  val : Nat
  validate : Bool := true
  size : Nat := 0
  resize : Resize := .other
  deriving DecidableEq, Repr

structure Decision where
  original : Value
  target : Value
  poison : Bool := false
  deriving DecidableEq, Repr

def Decision.unsafeResize (r : Decision) : Bool :=
  r.original.size != r.target.size &&
    (r.original.resize == .other || r.original.resize != r.target.resize)

structure Hit where
  id : Nat
  bitOffset : Nat
  value : Value
  deriving DecidableEq, Repr

/-- A hit never requests missing-value poison. Like libbpf, keep width metadata
from the first hit and compare offsets and numeric values across all hits. -/
def agree (first next : Hit) : Result Unit :=
  if next.bitOffset ≠ first.bitOffset then .error .ambiguousOffset
  else if next.value.val ≠ first.value.val then .error .ambiguousValue
  else .ok ()

structure Resolution where
  decision : Decision
  candidates : List Nat
  deriving DecidableEq, Repr

/-- On a total miss the caller's previous candidate list survives. -/
def select (pool : List Nat) (original : Value) (poisonMissing : Bool)
    (hits : List Hit) : Result Resolution :=
  match hits with
  | [] => .ok ⟨⟨original, { val := 0 }, poisonMissing⟩, pool⟩
  | first :: rest => do
    rest.forM (agree first)
    return ⟨⟨original, first.value, false⟩, hits.map Hit.id⟩

end Silmaril.Machine.BPF.Core
