module

public import Silmaril.Logic.Separation.Laws

/-!
# Concurrent triples with a shared invariant

Inspired by Neel Krishnaswami's λ_lab, in particular the moving frames and
partial safety of `ssa-v2` (concurrent §§5.7–5.8). These are new constructions.
See `docs/projects/compilers/ssa-separation-institution.md` for the scope and source pin.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution

open Silmaril.Logic.Separation (Resource)

/-- A demonic transition system. Each configuration consists of local control,
a shared state and the entire resource. A blocked configuration need not fault. -/
structure Process (R : Resource) (S X : Type) where
  Control : Type
  start : Control
  exits : Control → X → Prop
  fault : Control → S → R.carrier → Prop
  step : Control → S → R.carrier → Control → S → R.carrier → Prop

namespace Process

variable {R : Resource} {S X : Type}

/-- An annotation is independent of the current environment. Every step must
preserve the frame (in particular each singleton) and reestablish the bank
at the new shared state. Exit obligations concern the owned part alone. -/
structure Stable (m : Process R S X) (I : S → Set R.carrier)
    (Q : X → Set R.carrier) (A : m.Control → Set R.carrier) : Prop where
  exits : ∀ {c x}, m.exits c x → A c ⊆ Q x
  fault : ∀ {c s w F}, w ∈ R.sep (R.sep (A c) F) (I s) → ¬ m.fault c s w
  step : ∀ {c s w c' s' w' F}, w ∈ R.sep (R.sep (A c) F) (I s) →
    m.step c s w c' s' w' → w' ∈ R.sep (R.sep (A c') F) (I s')

/-- Local partial correctness. The witness may describe unbounded control. -/
def Triple (m : Process R S X) (I : S → Set R.carrier)
    (P : Set R.carrier) (Q : X → Set R.carrier) : Prop :=
  ∃ A, P ⊆ A m.start ∧ m.Stable I Q A

/-- Union of the stable annotations, giving a greatest safety predicate. -/
def safe (m : Process R S X) (I : S → Set R.carrier)
    (Q : X → Set R.carrier) (c : m.Control) : Set R.carrier :=
  {h | ∃ A, m.Stable I Q A ∧ h ∈ A c}

abbrev Config (m : Process R S X) := m.Control × S × R.carrier

def transition (m : Process R S X) (a b : m.Config) : Prop :=
  m.step a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2

/-- All finite prefixes including the empty one. Scheduling is unconstrained. -/
abbrev Reaches (m : Process R S X) := Relation.ReflTransGen m.transition

/-- The child and parent interleave on the *same* shared state and resource.
The join observes the parent's result only when both can exit. -/
def forkJoin (child : Process R S Unit) (parent : Process R S X) : Process R S X where
  Control := child.Control × parent.Control
  start := (child.start, parent.start)
  exits c x := child.exits c.1 () ∧ parent.exits c.2 x
  fault c s w := child.fault c.1 s w ∨ parent.fault c.2 s w
  step c s w c' s' w' :=
    (child.step c.1 s w c'.1 s' w' ∧ c'.2 = c.2) ∨
    (parent.step c.2 s w c'.2 s' w' ∧ c'.1 = c.1)

/-- Control passes to the second process by a resource-neutral step. -/
def seq (m : Process R S Unit) (n : Process R S X) : Process R S X where
  Control := m.Control ⊕ n.Control
  start := .inl m.start
  exits c x := c.elim (fun _ => False) (fun b => n.exits b x)
  fault c s w := c.elim (fun a => m.fault a s w) (fun b => n.fault b s w)
  step c s w c' s' w' :=
    match c, c' with
    | .inl a, .inl a' => m.step a s w a' s' w'
    | .inl a, .inr b => m.exits a () ∧ b = n.start ∧ s' = s ∧ w' = w
    | .inr _, .inl _ => False
    | .inr b, .inr b' => n.step b s w b' s' w'

/-- One indivisible operation with arbitrary enabled outcomes and explicit faults. -/
def atomic (bad : S → R.carrier → Prop) (update : S → R.carrier → S → R.carrier → Prop) :
    Process R S Unit where
  Control := Bool
  start := false
  exits c _ := c = true
  fault c s w := c = false ∧ bad s w
  step c s w c' s' w' := c = false ∧ c' = true ∧ update s w s' w'

end Process

namespace Mutex

variable (R : Resource)

/-- The unlocked bank owns the protected assertion. When locked it is empty. -/
def bank (L : Set R.carrier) (locked : Bool) : Set R.carrier :=
  if locked then {R.unit} else L

/-- An already locked mutex blocks. -/
def acquire : Process R Bool Unit :=
  .atomic (fun _ _ => False) (fun s w t v => s = false ∧ t = true ∧ v = w)

/-- Releasing an unlocked mutex faults. -/
def release : Process R Bool Unit :=
  .atomic (fun s _ => s = false) (fun s w t v => s = true ∧ t = false ∧ v = w)

def critical (body : Process R Bool Unit) : Process R Bool Unit :=
  (acquire R).seq (body.seq (release R))

end Mutex
end Silmaril.SSA.SeparationInstitution
