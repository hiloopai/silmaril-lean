module

public import Silmaril.Computability.BusyBeaver.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver

/-- A written symbol, direction bit (true for right), and target state. -/
abbrev InstructionCode := Nat × Bool × Nat

/-- A uniform code for arbitrary positive dimensions. Dimensions are stored as maxima, followed
by state rows and read-symbol columns. Missing entries are undefined. Written symbols and
targets are reduced modulo their dimensions, giving a total interpretation of every code.
Products, lists, options, naturals and booleans supply the Mathlib encoding. -/
abbrev TableCode := Nat × Nat × List (List (Option InstructionCode))

namespace TableCode

/-- Read a row and column, defaulting to an undefined instruction. -/
def entry (p : TableCode) (q a : Nat) : Option InstructionCode :=
  (p.2.2.getD q []).getD a none

/-- Interpret the entries in their finite state and symbol indices. -/
def machine (p : TableCode) : Machine (Fin (p.1 + 1)) (Fin (p.2.1 + 1)) :=
  ⟨fun q a => (p.entry q.val a.val).map fun (w, right, target) =>
    ⟨Fin.ofNat _ w, cond right .right .left, Fin.ofNat _ target⟩⟩

/-- Interpret a uniform code as a typed finite transition table. -/
def decode (p : TableCode) : Program := ⟨p.1, p.2.1, p.machine⟩

/-- Enumerate the entries of a typed table, preserving its two dimensions. -/
def encode (p : Program) : TableCode :=
  (p.maxState, p.maxSymbol, List.ofFn fun q => List.ofFn fun a =>
    (p.machine.transition q a).map fun i => (i.write.val,
      match i.move with | .left => false | .right => true, i.target.val))

/-- Canonicalize dimensions, row shape, and instruction indices by decoding and re-encoding. -/
def normalize (p : TableCode) : TableCode := encode p.decode

/-- Natural state, left tape nearest first, scanned symbol, and right tape nearest first. -/
abbrev Cfg := Nat × List Nat × Nat × List Nat

/-- Start in a supplied state over a word, with the head at its first cell. -/
def init (q : Nat) (word : List Nat) : Cfg :=
  (q, [], word.headD 0, word.tail)

/-- Execute an encoded instruction. Empty stack reads give the blank symbol zero. -/
def advance (p : TableCode) (c : Cfg) (i : InstructionCode) : Cfg :=
  let w := i.1 % (p.2.1 + 1)
  let q := i.2.2 % (p.1 + 1)
  cond i.2.1
    (q, w :: c.2.1, c.2.2.2.headD 0, c.2.2.2.tail)
    (q, c.2.1.tail, c.2.1.headD 0, w :: c.2.2.2)

/-- The lookup uses bounded natural representatives. -/
def step (p : TableCode) (c : Cfg) : Option Cfg :=
  (p.entry (c.1 % (p.1 + 1)) (c.2.2.1 % (p.2.1 + 1))).map (p.advance c)

/-- The configuration after exactly this many successful steps. -/
def runFrom (p : TableCode) (c : Cfg) : Nat → Option Cfg
  | 0 => some c
  | n + 1 => (p.runFrom c n).bind p.step

/-- Search for the first prefix in which an undefined instruction was attempted. -/
def evaluate (p : TableCode) : Part Nat :=
  Nat.rfindOpt fun n => cond (p.runFrom (init 0 []) n).isSome none (some n)

/-- Compare computations by their state and relative tape. The source semantics separately
records the absolute head position. -/
def view (p : TableCode) (c : Cfg) :
    Fin (p.1 + 1) × Turing.Tape (Fin (p.2.1 + 1)) :=
  let symbol := Fin.ofNat (p.2.1 + 1)
  (Fin.ofNat _ c.1, ⟨symbol c.2.2.1, Turing.ListBlank.mk (c.2.1.map symbol),
    Turing.ListBlank.mk (c.2.2.2.map symbol)⟩)

/-- Blank-start halting of the typed table represented by a code. -/
def Halts (p : TableCode) : Prop :=
  p.decode.machine.haltTime.Dom

end TableCode

/-- A transformer on typed tables is computable in the uniform representation when a total
computable code function realizes it on every canonical input code. -/
def TableComputable (f : Program → Program) : Prop :=
  ∃ g : TableCode → TableCode, Computable g ∧ ∀ p : Program, (g (TableCode.encode p)).decode = f p

end Silmaril.Computability.BusyBeaver
