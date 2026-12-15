module

public import Silmaril.SSA.SSANesting.Thms

/-! Finite fixed-point computation of Neel Krishnaswami's nesting condition. -/

@[expose] public section

namespace SSA.Ord.Flow

variable {B X Y : Type} [Fintype B] [DecidableEq B]

/-- Add the successors of the current set until it stops growing or runs out of fuel. -/
def saturate (next : Option B → Finset (Option B)) : Nat → Finset (Option B) → Finset (Option B)
  | 0, s => s
  | k + 1, s =>
    let t := s ∪ s.biUnion next
    if t = s then s else saturate next k t

variable (F : Flow B X Y)
  [∀ n x, Decidable (x ∈ F.use n)] [∀ n x, Decidable (x ∈ F.bound n)]
  [∀ n y, Decidable (y ∈ F.jump n)]

/-- Backwards propagation of one live name. Never step across its binding. -/
def liveBlocks (x : X) : Finset (Option B) :=
  let seed := Finset.univ.filter fun n => x ∈ F.use n ∧ x ∉ F.bound n
  let prev := fun
    | none => ∅
    | some b => Finset.univ.filter fun n => F.lab b ∈ F.jump n ∧ x ∉ F.bound n
  saturate prev (Fintype.card (Option B)) seed

variable [Fintype X]

/-- Union the live-in columns for the variables of a binder. -/
def directBlocks (p : Option B) : Finset (Option B) :=
  (Finset.univ.filter fun x => x ∈ F.bound p).biUnion F.liveBlocks

/-- Start with direct nesting so a self-pair detects a genuine cycle. -/
def nestedBlocks (p : Option B) : Finset (Option B) :=
  saturate F.directBlocks (Fintype.card (Option B)) (F.directBlocks p)

/-- Search an enumeration of labels for the nearest nester. Main is always a candidate. -/
def findNestParent (blocks : List B) (b : B) : Option (Option B) :=
  (none :: blocks.map some).find? fun p =>
    decide ((p = none ∨ some b ∈ F.nestedBlocks p) ∧
      ∀ q, some b ∈ F.nestedBlocks q → q = p ∨ p ∈ F.nestedBlocks q)

variable [Fintype Y] [DecidableEq Y]
  [∀ x, Decidable (x ∈ F.inp)] [∀ y, Decidable (y ∈ F.exit)]

/-- Check the naming convention and all three clauses of (N), without dominators. -/
def checkNesting : Bool :=
  decide ((∀ n x, x ∈ F.use n → x ∉ F.bound n) ∧
    (∀ n, n ∉ F.nestedBlocks n) ∧ (∀ x, none ∈ F.liveBlocks x → x ∈ F.inp) ∧
    (∀ n x, x ∈ F.use n → x ∈ F.inp ∨ ∃ p, x ∈ F.bound p) ∧
    (∀ n y, y ∈ F.jump n → y ∈ F.exit ∨ ∃ i, F.lab i = y))

end SSA.Ord.Flow
