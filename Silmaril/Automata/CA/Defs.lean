module

public import Init.Data.List.Attach
public import Init.Data.List.Erase
public import Init.Data.Int.Basic

/-! Finite-neighborhood cellular automata on the integer plane. The same
local rule acts at every site, as in Hedlund's treatment of shift dynamics
(1969, DOI 10.1007/BF01691062). -/

@[expose] public section
namespace Silmaril.Automata.CA

universe u

/-- An integer lattice site or relative offset, in `(x, y)` order. -/
abbrev Cell := Int × Int

def Cell.add (p q : Cell) : Cell := (p.1 + q.1, p.2 + q.2)

def Cell.sub (p q : Cell) : Cell := (p.1 - q.1, p.2 - q.2)

/-- A configuration on the whole plane. -/
abbrev Config (State : Type u) := Cell → State

/-- Move the configuration by `shift`. The old site `p` moves to `p + shift`. -/
def Config.translate {State : Type u} (shift : Cell) (config : Config State) : Config State :=
  fun p => config (p.sub shift)

/-- A local rule whose input is indexed by a finite list of relative offsets. -/
structure Rule (State : Type u) where
  offsets : List Cell
  update : ({d : Cell // d ∈ offsets} → State) → State

/-- A synchronous update. All sites read the same previous configuration. -/
def Rule.step {State : Type u} (rule : Rule State) (config : Config State) : Config State :=
  fun p => rule.update fun d => config (p.add d.val)

/-- Apply the synchronous update `ticks` times. -/
def Rule.evolve {State : Type u} (rule : Rule State) : Nat → Config State → Config State
  | 0, config => config
  | ticks + 1, config => rule.step (rule.evolve ticks config)

/-- Binary dynamics with a stable all-dead background. -/
structure BinaryRule extends Rule Bool where
  quiescent : toRule.update (fun _ => false) = false

/-- Finite input data listing the live sites. Order and repetitions have no
effect on the represented configuration. Every unlisted site is dead. -/
abbrev Pattern := List Cell

def Pattern.toConfig (pattern : Pattern) : Config Bool :=
  fun p => decide (p ∈ pattern)

def Pattern.translate (shift : Cell) (pattern : Pattern) : Pattern :=
  pattern.map (fun p => p.add shift)

/-- Sites that read at least one listed live site. If `q` is live and a
site reads offset `d`, that site is `q - d`. -/
def Pattern.candidates (rule : BinaryRule) (pattern : Pattern) : List Cell :=
  (pattern.flatMap fun q => rule.offsets.map fun d => q.sub d).eraseDups

/-- Evaluate the infinite rule only at candidate sites. -/
def Pattern.step (rule : BinaryRule) (pattern : Pattern) : Pattern :=
  (pattern.candidates rule).filter (rule.toRule.step pattern.toConfig)

/-- Apply the finite update `ticks` times. -/
def Pattern.evolve (rule : BinaryRule) : Nat → Pattern → Pattern
  | 0, pattern => pattern
  | ticks + 1, pattern => (Pattern.evolve rule ticks pattern).step rule

/-- Executable equality of the represented live sites. -/
def Pattern.sameCells (left right : Pattern) : Bool :=
  left.all right.toConfig && right.all left.toConfig

end Silmaril.Automata.CA
