module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs

@[expose] public section

/-! # Hints between metadata and instructions

The payload keeps bodies hint-free, and `Metadata` keys each hint by instruction
ordinal (`Target.Walk`). Two conversions connect this to instruction-level hints:
* `attachHints` wraps the instruction at each ordinal in a `hinted` node; the binary
  writer encodes such a body and records each hint at its opcode's offset.
* `detachHints` goes the other way. Wax source attaches hints to instructions
  (`#[likely]`), and so does a reader that decodes `metadata.code.*` sections at offsets.

Ordinals count the instructions of the hint-free body. A hint whose ordinal is not an
instruction of the body is an error for the writer (`attachHints` reports the hints
it did not place).
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- The hints at one ordinal. -/
def hintAt (hs : List (Nat × Hints Nat)) (n : Nat) : Option (Hints Nat) :=
  (hs.find? (·.1 == n)).map (·.2)

mutual

/-- Wrap the instructions at the hinted ordinals, starting the count at `n`; returns the
next ordinal. -/
def attachInstr (hs : List (Nat × Hints Nat)) : BInstr → Nat → BInstr × Nat
  | i, n =>
    let wrap (j : BInstr) : BInstr := match hintAt hs n with
      | some h => .hinted h j
      | none => j
    match i with
    | .block l t b => let (b', k) := attachList hs b (n + 1); (wrap (.block l t b'), k)
    | .loop l t b => let (b', k) := attachList hs b (n + 1); (wrap (.loop l t b'), k)
    | .if l t a e =>
        let (a', k) := attachList hs a (n + 1)
        let (e', k') := attachList hs e k
        (wrap (.if l t a' e'), k')
    | .tryTable l t cs b => let (b', k) := attachList hs b (n + 1); (wrap (.tryTable l t cs b'), k)
    | .try l t b cs ca =>
        let (b', k) := attachList hs b (n + 1)
        let (cs', k') := attachCatches hs cs k
        let (ca', k'') := attachOpt hs ca k'
        (wrap (.try l t b' cs' ca'), k'')
    | .hinted h j => let (j', k) := attachInstr hs j n; (.hinted h j', k)
    | j => (wrap j, n + 1)

def attachList (hs : List (Nat × Hints Nat)) : List BInstr → Nat → List BInstr × Nat
  | [], n => ([], n)
  | i :: is, n =>
    let (i', k) := attachInstr hs i n
    let (is', k') := attachList hs is k
    (i' :: is', k')

def attachCatches (hs : List (Nat × Hints Nat)) :
    List (Nat × List BInstr) → Nat → List (Nat × List BInstr) × Nat
  | [], n => ([], n)
  | (t, b) :: cs, n =>
    let (b', k) := attachList hs b n
    let (cs', k') := attachCatches hs cs k
    ((t, b') :: cs', k')

def attachOpt (hs : List (Nat × Hints Nat)) :
    Option (List BInstr) → Nat → Option (List BInstr) × Nat
  | none, n => (none, n)
  | some b, n => let (b', k) := attachList hs b n; (some b', k)

end

/-- Attach a function's hints to its body, failing if a hint's ordinal is past the end
of the body or two hints share an ordinal. -/
def attachHints (hs : List (Nat × Hints Nat)) (body : List BInstr) :
    Except String (List BInstr) :=
  let (b, count) := attachList hs body 0
  let ords := hs.map (·.1)
  if ords.any (· ≥ count) then .error "a hint's instruction ordinal is past the end of the body"
  else if !(ords.eraseDups.length == ords.length) then .error "two hints share an instruction ordinal"
  else .ok b

mutual

/-- Remove `hinted` wrappers, recording each hint at its instruction's ordinal. -/
def detachInstr : BInstr → Nat → BInstr × Nat × List (Nat × Hints Nat)
  | .hinted h j, n => let (j', k, hs) := detachInstr j n; (j', k, (n, h) :: hs)
  | .block l t b, n => let (b', k, hs) := detachList b (n + 1); (.block l t b', k, hs)
  | .loop l t b, n => let (b', k, hs) := detachList b (n + 1); (.loop l t b', k, hs)
  | .if l t a e, n =>
      let (a', k, hs) := detachList a (n + 1)
      let (e', k', hs') := detachList e k
      (.if l t a' e', k', hs ++ hs')
  | .tryTable l t cs b, n => let (b', k, hs) := detachList b (n + 1); (.tryTable l t cs b', k, hs)
  | .try l t b cs ca, n =>
      let (b', k, hs) := detachList b (n + 1)
      let (cs', k', hs') := detachCatches cs k
      let (ca', k'', hs'') := detachOpt ca k'
      (.try l t b' cs' ca', k'', hs ++ hs' ++ hs'')
  | j, n => (j, n + 1, [])

def detachList : List BInstr → Nat → List BInstr × Nat × List (Nat × Hints Nat)
  | [], n => ([], n, [])
  | i :: is, n =>
    let (i', k, hs) := detachInstr i n
    let (is', k', hs') := detachList is k
    (i' :: is', k', hs ++ hs')

def detachCatches : List (Nat × List BInstr) → Nat →
    List (Nat × List BInstr) × Nat × List (Nat × Hints Nat)
  | [], n => ([], n, [])
  | (t, b) :: cs, n =>
    let (b', k, hs) := detachList b n
    let (cs', k', hs') := detachCatches cs k
    ((t, b') :: cs', k', hs ++ hs')

def detachOpt : Option (List BInstr) → Nat →
    Option (List BInstr) × Nat × List (Nat × Hints Nat)
  | none, n => (none, n, [])
  | some b, n => let (b', k, hs) := detachList b n; (some b', k, hs)

end

/-- A body's hint-free form and its hints by ordinal. -/
def detachHints (body : List BInstr) : List BInstr × List (Nat × Hints Nat) :=
  let (b, _, hs) := detachList body 0
  (b, hs)

end Silmaril.Wasm.Wax.Full.Target
