module

public import Silmaril.Numeric.Superaccumulator.Defs
public import Std.Data.ExtTreeMap

/-! # Buffered binary64 sums with a wrapping word per sign and exponent -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Buffered

open Ieee754

def limit : ℕ := 4096
def raw (x : Binary64) : BitVec 64 := x.bits
def key (x : Binary64) : ℕ := (raw x).toNat / 2 ^ 52
def exponent (i : ℕ) : ℕ := i % 2048
def negative (i : ℕ) : Bool := i.testBit 11
def keyShift (i : ℕ) : ℕ := exponent i - 1
def leading (i : ℕ) : ℕ := if exponent i = 0 then 0 else 2 ^ 52

/-- One raw sum modulo 2^64. Count up from zero to 4096 inclusive. -/
structure Batch where
  word : BitVec 64 := 0
  used : ℕ := 0
  deriving DecidableEq, Repr

/-- For a matching key and a nonfull batch. The streaming driver checks both. -/
def Batch.push (b : Batch) (x : Binary64) : Batch := ⟨b.word + raw x, b.used + 1⟩

/-- Fill the unused slots with just the repeated sign and exponent. -/
def Batch.fractions (b : Batch) (i : ℕ) : ℕ :=
  (b.word + BitVec.ofNat 64 ((limit - b.used) * (i * 2 ^ 52))).toNat

/-- Restore the leading bits *after* widening the corrected word. -/
def Batch.coefficient (b : Batch) (i : ℕ) : ℕ :=
  b.fractions i + b.used * leading i

def align (i n : ℕ) : ℤ :=
  (if negative i then -(n : ℤ) else (n : ℤ)) * 2 ^ keyShift i

def Batch.grid (b : Batch) (i : ℕ) : ℤ := align i (b.coefficient i)

/-- An unsigned transfer at any intra-limb offset below 32. The sink
chooses the offset and starting limb according to its own quantum. -/
structure Limbs where
  lo : ℕ
  mid : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Batch.limbs (b : Batch) (i offset : ℕ) : Limbs :=
  let v := b.coefficient i * 2 ^ offset
  ⟨v % 2 ^ 32, v / 2 ^ 32 % 2 ^ 32, v / 2 ^ 64⟩

/-- The fraction sum is a proof witness, never stored in a live bin. -/
def Batch.Rep (b : Batch) (i f : ℕ) : Prop :=
  b.used ≤ limit ∧ f ≤ b.used * (2 ^ 52 - 1) ∧
    b.word = BitVec.ofNat 64 (b.used * (i * 2 ^ 52) + f)

/-- Transfer a full batch before consuming the next matching word. -/
def Batch.next (b : Batch) (i : ℕ) (x : Binary64) : Batch × ℤ :=
  if b.used = limit then (({} : Batch).push x, b.grid i) else (b.push x, 0)

abbrev Bins := Std.ExtTreeMap ℕ Batch
abbrev Dense := State .binary64 .sum

structure Acc where
  bins : Bins := ∅
  committed : ℤ := 0
  count : ℕ := 0
  summary : Summary := {}

/-- Only finite keys occur. Each occupied bin has a nonempty bounded batch. -/
def Acc.Valid (a : Acc) : Prop :=
  ∀ i b, a.bins[i]? = some b →
    i < 4096 ∧ exponent i ≠ 2047 ∧ 0 < b.used ∧ ∃ f, b.Rep i f

def Acc.add (a : Acc) (x : Binary64) : Acc :=
  let i := key x
  if exponent i = 2047 then
    { a with count := a.count + 1, summary := a.summary.merge (scalarSummary x) }
  else
    let p := (a.bins[i]?.getD {}).next i x
    { bins := a.bins.insert i p.1
      committed := a.committed + p.2
      count := a.count + 1
      summary := a.summary.merge (.finite (negative i)) }

/-- Optional early transfer. Absent keys have no effect. -/
def Acc.flush (a : Acc) (i : ℕ) : Acc :=
  { a with bins := a.bins.erase i, committed := a.committed + (a.bins[i]?.getD {}).grid i }

def pending (bins : Bins) : ℤ := bins.foldl (fun z i b => z + b.grid i) 0

def Acc.drain (a : Acc) : Dense :=
  ⟨a.committed + pending a.bins, a.count, a.summary⟩

/-- Join independent groups by draining both to the dense sink. -/
def Acc.merge (a b : Acc) : Acc :=
  let d := a.drain.merge b.drain
  { committed := d.total, count := d.count, summary := d.summary }

def collect (xs : List Binary64) : Acc := xs.foldl Acc.add {}

def sumWith (mode : RoundingMode) (xs : List Binary64) : Result Binary64 :=
  (collect xs).drain.finish mode

/-- Streaming, early transfers, arbitrary binary grouping and reordering. -/
inductive Run : List Binary64 → Acc → Prop
  | empty : Run [] {}
  | add {xs a} (x : Binary64) : Run xs a → Run (xs ++ [x]) (a.add x)
  | flush {xs a} (i : ℕ) : Run xs a → Run xs (a.flush i)
  | merge {xs ys a b} : Run xs a → Run ys b → Run (xs ++ ys) (a.merge b)
  | perm {xs ys a} : Run xs a → xs.Perm ys → Run ys a

end Silmaril.Numeric.Superaccumulator.Buffered
