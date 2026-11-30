module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.CompleteLatticeIntervals

/-! Relational linking for abstract objects and observations. Lists specify a
right-associated schedule. Multisets and sets existentially hide the schedule. -/

@[expose] public section
namespace Silmaril.Semantics.Linking.Relational

universe u v w x y z

/-- Two inputs and one output, with separate types and universes for all three. -/
abbrev LinkRel (Left : Type u) (Right : Type v) (Out : Type w) := SetRel (Left × Right) Out

/-- The homogeneous relation used when outputs can serve as either input. -/
abbrev BinaryLink (A : Type u) := LinkRel A A A

/-- Select witnesses independently at each ordered input pair. -/
abbrev WitnessProposals {Left : Type u} {Right : Type v} (Witness : Left → Right → Type w) :=
  ∀ left right, Set (Witness left right)

section

variable {Left : Type u} {Right : Type v} {Out : Type w}
variable {Witness : Left → Right → Type x}

/-- Project each selected witness to the output it produces at its input pair. -/
def ofWitnesses (proposals : WitnessProposals Witness)
    (output : ∀ left right, Witness left right → Out) : LinkRel Left Right Out :=
  {p |
    let ((left, right), out) := p
    ∃ witness ∈ proposals left right, out = output left right witness}

/-- Pull an abstract relation back along separately supplied observations. An
object relation can be intersected with port and footprint constraints obtained
by applying `comap` independently to each observation. -/
def comap {LeftView : Type x} {RightView : Type y} {OutView : Type z}
    (link : LinkRel LeftView RightView OutView) (leftView : Left → LeftView)
    (rightView : Right → RightView) (outView : Out → OutView) : LinkRel Left Right Out :=
  Set.preimage (Prod.map (Prod.map leftView rightView) outView) link

end

/-- Right-associated fold with a supplied initial state. Each input can have a
separate type from the intermediate and final states. The empty list gives the
supplied state. -/
def foldFrom {Item : Type u} {State : Type v} (step : LinkRel Item State State)
    (seed : State) : List Item → Set State
  | [] => {seed}
  | item :: rest => {out | ∃ tail ∈ foldFrom step seed rest, ((item, tail), out) ∈ step}

variable {A : Type u}

/-- Relational reassociation compares the possible outcomes of two schedules. -/
def Associative (link : BinaryLink A) : Prop :=
  ∀ a b c out,
    (∃ ab, ((a, b), ab) ∈ link ∧ ((ab, c), out) ∈ link) ↔
    (∃ bc, ((b, c), bc) ∈ link ∧ ((a, bc), out) ∈ link)

def Commutative (link : BinaryLink A) : Prop :=
  ∀ a b out, ((a, b), out) ∈ link ↔ ((b, a), out) ∈ link

/-- Linking two copies admits exactly the unchanged object. -/
def Idempotent (link : BinaryLink A) : Prop :=
  ∀ a out, ((a, a), out) ∈ link ↔ out = a

/-- Right-associated fold with a singleton as its own result. The empty list
admits no outcome, so the fold requires no choice of link unit. -/
def listFold (link : BinaryLink A) : List A → Set A
  | [] => ∅
  | [a] => {a}
  | a :: b :: rest => {out | ∃ tail ∈ listFold link (b :: rest), ((a, tail), out) ∈ link}

abbrev listLink (link : BinaryLink A) : SetRel (List A) A :=
  {p | p.2 ∈ listFold link p.1}

/-- Hide order by accepting an outcome from any representative of the multiset. -/
def multisetLink (link : BinaryLink A) : SetRel (Multiset A) A :=
  {p | ∃ xs : List A, (xs : Multiset A) = p.1 ∧ (xs, p.2) ∈ listLink link}

/-- Hide multiplicity as well as order by accepting any multiset of the given
support. Infinite supports and the empty support admit no finite link outcome. -/
def supportLink (link : BinaryLink A) : SetRel (Set A) A :=
  {p | ∃ bag : Multiset A, {a | a ∈ bag} = p.1 ∧ (bag, p.2) ∈ multisetLink link}

end Silmaril.Semantics.Linking.Relational
