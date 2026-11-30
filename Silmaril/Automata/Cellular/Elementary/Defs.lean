module

public import Silmaril.Semantics.Cellular.RadiusOne.Defs

@[expose] public section

/-!
# Elementary cellular automata on the integer line

For the rule numbering, see Stephen Wolfram, *A New Kind of Science* (2002),
pp. 53–55, <https://www.wolframscience.com/nks/p53--more-cellular-automata/>.
-/

namespace Silmaril.Automata.Cellular.Elementary

open Silmaril.Semantics.Cellular

/-- An elementary rule number in the range 0 through 255. -/
abbrev RuleNumber := Fin 256

/-- The next cell value as a function of the left, center and right cells, in that order. -/
abbrev LocalRule := RadiusOne.LocalRule Bool

/-- A binary configuration indexed by all integer sites. -/
abbrev Config := RadiusOne.Config Bool

/-- Check the range of a natural-number rule code, with no modular reduction. -/
def ruleOfNat (n : Nat) : Option RuleNumber :=
  if h : n < 256 then some ⟨n, h⟩ else none

/-- Read the three cells as a binary numeral, with the left cell most significant. -/
def neighborhoodIndex (left center right : Bool) : Fin 8 :=
  ⟨4 * left.toNat + 2 * center.toNat + right.toNat, by
    cases left <;> cases center <;> cases right <;> decide⟩

/-- Wolfram decoding. Neighborhood `000` selects bit 0 and `111` selects bit 7. -/
def localRule (number : RuleNumber) : LocalRule :=
  fun left center right => number.val.testBit (neighborhoodIndex left center right).val

/-- Encode the outputs for `000` through `111` as a little-endian list of bits. -/
def ruleNumber (rule : LocalRule) : RuleNumber :=
  let bits := List.ofFn fun i : Fin 8 =>
    rule (i.val.testBit 2) (i.val.testBit 1) (i.val.testBit 0)
  ((BitVec.ofBoolListLE bits).cast List.length_ofFn).toFin

/-- Wolfram Rule 110. -/
def rule110 : RuleNumber := 110

/-- One synchronous radius-one step on the entire integer line. -/
abbrev step (rule : LocalRule) (config : Config) : Config :=
  RadiusOne.step rule config

/-- Iterate the global step exactly `time` times. -/
abbrev evolve (rule : LocalRule) : Nat → Config → Config :=
  RadiusOne.evolve rule

/-- Read `width` consecutive cells starting at `left`, in increasing site order. -/
def window (config : Config) (left : Int) : Nat → List Bool
  | 0 => []
  | width + 1 => config left :: window config (left + 1) width

/-- Apply the local rule to each consecutive triple. The output contains only centers
whose entire neighborhood is in the input, and its left edge moves one site right. -/
def stepWindow (rule : LocalRule) : List Bool → List Bool
  | left :: center :: right :: rest =>
    rule left center right :: stepWindow rule (center :: right :: rest)
  | _ => []

/-- Iterate the shrinking finite-window step. An empty window remains empty. -/
def evolveWindow (rule : LocalRule) : Nat → List Bool → List Bool
  | 0, cells => cells
  | time + 1, cells => evolveWindow rule time (stepWindow rule cells)

/-- Observe exactly `width` cells starting at `left` after `time` steps.
Sample `time` extra cells on each side at time zero and discard one cell from
each end at each step. The sampled cells come from the supplied configuration. -/
def observe (rule : LocalRule) (time : Nat) (config : Config) (left : Int)
    (width : Nat) : List Bool :=
  evolveWindow rule time (window config (left - (time : Int)) (width + 2 * time))

end Silmaril.Automata.Cellular.Elementary
