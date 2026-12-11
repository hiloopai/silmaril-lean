module

public import Silmaril.X86.Datatype.Packed.Defs

/-! Palette 1 with eight names and sixteen 64-byte rows per name.
All images are values. A store returns a partial byte family. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.AMX

abbrev Name := Fin 8
abbrev Index := Fin 16
abbrev Tile := Index → BitVec 512

theorem bytes : Datatype.Packed 512 8 := ⟨by decide, by decide⟩
theorem words : Datatype.Packed 512 32 := ⟨by decide, by decide⟩

structure Shape where
  rows : Nat
  colsb : Nat
  deriving DecidableEq, Repr

def Shape.valid (s : Shape) : Bool :=
  s.rows ≤ 16 && s.colsb ≤ 64 && ((s.rows == 0) == (s.colsb == 0))

structure Config where
  shape : Name → Shape
  start : UInt8 := 0

def Config.valid (c : Config) : Bool :=
  (List.finRange 8).all fun i => (c.shape i).valid

structure State where
  config : Config
  valid : config.valid = true
  data : Name → Tile

/-- No configured bank in palette zero. -/
def tilerelease : Option State := none

/-- A missing input selects palette zero. An invalid palette-1 shape is an error. -/
def ldtilecfg : Option Config → Except Unit (Option State)
  | none => .ok tilerelease
  | some c =>
    if h : c.valid then .ok (some ⟨c, h, fun _ _ => 0⟩) else .error ()

def sttilecfg (s : Option State) : Option Config := s.map State.config

def finish (s : State) : State :=
  ⟨{ s.config with start := 0 }, s.valid, s.data⟩

def replace (s : State) (d : Name) (value : Tile) : State :=
  { finish s with data := fun i => if i = d then value else s.data i }

def tilezero (s : State) (d : Name) : Option State :=
  if (s.config.shape d).rows > 0 then some (replace s d (fun _ => 0)) else none

/-- Completed TILELOADD / TILELOADDT1 transfer, preserving the restart prefix. -/
def loadRows (shape : Shape) (start : Nat) (old src : Tile) : Tile := fun r =>
  if r.val < start then old r else
    bytes.pack fun j =>
      if r.val < shape.rows ∧ j.val < shape.colsb then bytes.get (src r) j else 0

/-- AMX-E3. Configuration admits widths which cannot be transferred. -/
def Shape.canTransfer (shape : Shape) (start : Nat) : Bool :=
  start < shape.rows && shape.colsb % 4 == 0

def tileloadd (s : State) (d : Name) (src : Tile) : Option State :=
  let shape := s.config.shape d
  let start := s.config.start.toNat
  if shape.canTransfer start then some (replace s d (loadRows shape start (s.data d) src)) else none

abbrev Transfer := Index → Fin 64 → Option (BitVec 8)

def tilestored (s : State) (a : Name) : Option (State × Transfer) :=
  let shape := s.config.shape a
  let start := s.config.start.toNat
  if shape.canTransfer start then
    some (finish s, fun r j =>
      if start ≤ r.val ∧ r.val < shape.rows ∧ j.val < shape.colsb then
        some (bytes.get (s.data a r) j) else none)
  else none

/-- TMUL limits in dwords (K) and bytes (N). -/
structure Profile where
  maxK : Nat := 16
  maxN : Nat := 64

/-- AMX-E4 shape and alias checks. Validity of each shape follows from the bank. -/
def compatible (p : Profile) (c : Config) (d a b : Name) : Bool :=
  let D := c.shape d
  let A := c.shape a
  let B := c.shape b
  d != a && d != b && a != b &&
  D.rows > 0 && A.rows > 0 && B.rows > 0 &&
  D.colsb % 4 == 0 && A.colsb % 4 == 0 && B.colsb % 4 == 0 &&
  D.rows == A.rows && D.colsb == B.colsb && A.colsb / 4 == B.rows &&
  B.rows ≤ p.maxK && D.colsb ≤ p.maxN

abbrev Word := BitVec 32
abbrev Cell := Word → List (Word × Word) → Word

/-- Each right-hand dword is a vertical group from the logical right matrix. -/
def pairs (k : Nat) (a b : Tile) (r j : Index) : List (Word × Word) :=
  ((List.finRange 16).take k).map fun i => (words.get (a r) i, words.get (b i) j)

def product (cell : Cell) (shape : Shape) (k : Nat) (d a b : Tile) : Tile := fun r =>
  words.pack fun j =>
    if r.val < shape.rows ∧ j.val < shape.colsb / 4 then
      cell (words.get (d r) j) (pairs k a b r j)
    else 0

def dot (cell : Cell) (p : Profile) (s : State) (d a b : Name) : Option State :=
  if compatible p s.config d a b then
    some (replace s d (product cell (s.config.shape d) (s.config.shape b).rows
      (s.data d) (s.data a) (s.data b)))
  else none

end Silmaril.X86.Intrinsics.AMX
