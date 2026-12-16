module

public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms
public import Silmaril.SSA.RARawTriples.Thms

/-! # One shared atomic location

New invariants for Neel Krishnaswami's original `raW` in *ssa-v2*,
parallel §§9.4(e), 11.5. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.SeparationComparison.History
open Nom RA

variable {A V : Type} [DecidableEq A] [Nominal A V]

/-- Every message carries a permitted value and publishes its own timestamp.
No other view coordinate is constrained here. -/
def Messages (x : A) (P : V → Prop) (H : Hist A V) : Prop :=
  ∀ t v U, H.msg t = some (v, U) → P v ∧ U.ts x = t

/-- The shared part contains the entire history at x. Other cells are permitted. -/
def Shared (x : A) (P : V → Prop) : Set (WStore A V) :=
  {s | ∃ H, s.1.val x = some (.hist H) ∧ Messages x P H}

/-- The private view stays at the same key, never retreats at any location,
and meets an action-specific condition on the return and new view. -/
def Post {B : Type} (τ : A) (U : View A) (R : B → View A → Prop) : Set (B × WStore A V) :=
  {p | ∃ U', p.2.1.val τ = some (.view U') ∧ (∀ y, U.ts y ≤ U'.ts y) ∧ R p.1 U'}

/-- The thread still owns its view and has seen at least the indicated timestamps. -/
def Own (τ : A) (U : View A) : Set (WStore A V) :=
  {h | ∃ U', h.1.val τ = some (.view U') ∧ ∀ y, U.ts y ≤ U'.ts y}

/-- Actions of a thread accessing one unlocked location. Writes and successful
CAS may publish only permitted values. Choice can select either branch. -/
inductive Access (τ x : A) (P : V → Prop) : (raSig A V).Act → Prop
  | read : Access τ x P ⟨.read, (τ, x)⟩
  | write {v} : P v → Access τ x P ⟨.write, (τ, x, v)⟩
  | cas {test v} : P v → Access τ x P ⟨.cas, (τ, x, test, v)⟩
  | choice : Access τ x P ⟨.ch, ()⟩

variable [Infinite A]

/-- Two unsynchronized threads use the same history. The left writes and
the right reads. Neither thread acquires a lock or copies the other's view. -/
noncomputable def pair (τ ρ x : A) (v : V) : Tree (raSig A V).R (Unit × V) :=
  raWSched.inter (Tree.op (⟨RKind.write, (τ, x, v)⟩ : (raSig A V).Act))
    (Tree.op (⟨RKind.read, (ρ, x)⟩ : (raSig A V).Act))

/-- Two initially zero views and one initial message, for distinct keys. -/
noncomputable def initial (τ ρ x : A) (n : ℕ) : WStore A (Val A) :=
  ⟨Silmaril.SSA.RARawTriples.initial {τ, ρ} (Heap.single x (.num n)),
    Silmaril.SSA.RARawTriples.initial_wf _ _⟩

end SSA.SeparationComparison.History
