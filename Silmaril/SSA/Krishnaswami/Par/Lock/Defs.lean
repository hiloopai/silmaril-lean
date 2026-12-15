module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.Exclusive

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Lock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Locks (lab-assertions-par.md §8)

A machine `M` reads the actions of a lock locally: `acquire i` adds a heap of `R i` to the part of
the thread, and `release i` takes one off (par 8.3).  The machine with the locks has, in its
state, the set of the locks that are free; there `acquire i` waits until `i` is free and takes it,
`release i` frees it, and neither changes the heap (par 8.6).

* `Locks M ι`: which actions are `acquire i` and `release i`, what each lock guards, and how `M`
  reads the two actions.
* `BigStar R F ρ`: `ρ` is a product of one heap of `R i` for each `i ∈ F`.
* `Free ι`, `lockAlg`: the component of the state that says which locks are free.  One part has
  it, or none has.
* `lockMachine ℒ`: the machine with the locks.
* `LockInv ℒ`: the part of the state that the threads share: a heap of `R i` for each free lock,
  and what was released to a lock that was free.
* `PersInv.lockSafe`, `Locks.safe`: a tree with a triple in `M` is safe in the machine with the
  locks, sharing `LockInv ℒ` (par 8.4).  So it may be a thread of a `par` there (`Safe.inter`),
  and it may be sequenced (`Safe.bind`).
* `lockMachine_equivariant`, `Sched.lock`: the machine with the locks is equivariant if the
  locks have no names, and it has a scheduler if the machine has.
* `Locks.inter_triple`: the rule of `par` with locks, as a triple of `c₁ ∥ c₂` in the machine with
  the locks.
* `Locks.ofFamily`, `Locks.ofFamily_closed`: locks from a family of pairs of actions.
* `ghostLocks`: the locks whose two actions are `inhale` and `exhale` of a family, in the machine
  with ghost steps.  Their heaps have no name beyond those of the family.

Nothing here asks for (I8).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- The actions of a lock. -/
inductive LockOp (ι : Type u) : Type u
  | acq (i : ι)
  | rel (i : ι)

/-- The component of the state for the locks: `some F` is the set of the locks that are free,
and `none` is the component of a part that has no lock. -/
inductive Free (ι : Type u) : Type u
  | none : Free ι
  | some (F : Finset ι) : Free ι

section BigStar

variable {W : Type*} [SepAlg W] {ι : Type*} [DecidableEq ι]

/-- `ρ` is a product of one heap of `R i` for each `i ∈ F`. -/
inductive BigStar (R : ι → Set W) : Finset ι → W → Prop
  | nil : BigStar R ∅ emp
  | cons {F : Finset ι} {i : ι} {r ρ ρ' : W} :
      i ∉ F → r ∈ R i → BigStar R F ρ → Join r ρ ρ' → BigStar R (insert i F) ρ'

end BigStar

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

/-- Locks: which actions are `acquire i` and `release i`, the results they may have, what each
lock guards, and what the machine does at the two actions. -/
structure Locks (ι : Type u) where
  op : S.Act → Option (LockOp ι)
  ok : (a : S.Act) → S.R a → Prop
  R : ι → Set W
  hacq : ∀ a i, op a = some (.acq i) → ∀ b, ok a b → ∀ h r h', r ∈ R i → Join h r h' →
    ∃ O, M.step a h = some O ∧ Res.mk ∅ (b, h') ∈ O
  hrel : ∀ a i, op a = some (.rel i) → ∀ h, M.step a h ≠ none → ∃ r h'', r ∈ R i ∧
    Join h'' r h ∧ ∀ b, ok a b → ∃ O, M.step a h = some O ∧ Res.mk ∅ (b, h'') ∈ O

variable {M}

/-- Locks that have no names. -/
structure Locks.Closed (ℒ : M.Locks ι) : Prop where
  op_smul : ∀ (π : FinPerm 𝔸) (a : S.Act), ℒ.op (π • a) = ℒ.op a
  ok_smul : ∀ (π : FinPerm 𝔸) (a : S.Act) (b : S.R a), ℒ.ok (π • a) (π • b) ↔ ℒ.ok a b
  R_smul : ∀ (π : FinPerm 𝔸) (i : ι) (r : W), r ∈ ℒ.R i → π • r ∈ ℒ.R i

/-! ## The state with the locks -/

instance instNominalFree : Nominal 𝔸 (Free ι) := Nominal.discrete 𝔸 (Free ι)

/-- A state and the locks.  The locks are a part that cannot be shared. -/
instance lockAlg : NomSepAlg 𝔸 (W × Free ι) where
  toNominal := inferInstance
  Join x y z := Join x.1 y.1 z.1 ∧
    ((x.2 = (Free.none : Free ι) ∧ z.2 = y.2) ∨
      (y.2 = (Free.none : Free ι) ∧ z.2 = x.2))
  emp := (emp, (Free.none : Free ι))
  join_comm := fun ⟨h, hf⟩ => ⟨join_comm h, hf.symm⟩
  join_assoc := by exact Proofs.Exclusive.assoc (Free.none : Free ι)
  join_emp := fun x => ⟨join_emp x.1, Or.inr ⟨rfl, rfl⟩⟩
  join_func := by exact Proofs.Exclusive.func (Free.none : Free ι)
  join_cancel := by exact Proofs.Exclusive.cancel (Free.none : Free ι)
  join_smul := fun π _ _ _ ⟨h, hf⟩ => ⟨NomSepAlg.join_smul π h, hf⟩

/-! ## The machine with the locks -/

variable [DecidableEq ι]

/-- The step of the machine with the locks, by what the action is. -/
def lockStep (ℒ : M.Locks ι) (a : S.Act) (x : W × Free ι) :
    Option (LockOp ι) → Option (Set (Res 𝔸 (S.Ret a.kind × (W × Free ι))))
  | some (.acq i) => some {o | ∃ (b : S.R a) (F : Finset ι), x.2 = (Free.some F : Free ι) ∧
      i ∈ F ∧ ℒ.ok a b ∧ o = Res.mk ∅ (b, (x.1, (Free.some (F.erase i) : Free ι)))}
  | some (.rel i) => some {o | ∃ (b : S.R a) (F : Finset ι), x.2 = (Free.some F : Free ι) ∧
      ℒ.ok a b ∧ o = Res.mk ∅ (b, (x.1, (Free.some (insert i F) : Free ι)))}
  | none => (M.step a x.1).map fun O =>
      {o | ∃ B b w', Res.mk B (b, w') ∈ O ∧ o = Res.mk B (b, (w', x.2))}

/-- The machine with the locks.  `acquire i` has no outcome unless `i` is free: it is blocked,
and does not fault.  Any action that is not of a lock is a step of the machine. -/
def lockMachine (ℒ : M.Locks ι) : Machine 𝔸 S (W × Free ι) where
  step a x := lockStep ℒ a x (ℒ.op a)

/-- The part of the state that the threads share: a heap of `R i` for each free lock, and
what was released to a lock that was free. -/
def LockInv (ℒ : M.Locks ι) : Set (W × Free ι) :=
  {s | ∃ F ρ γ, s.2 = (Free.some F : Free ι) ∧ BigStar ℒ.R F ρ ∧ Join ρ γ s.1}

/-- A set of states, as a set of parts that have no lock. -/
def up (ι : Type u) (P : Set W) : Set (W × Free ι) :=
  {x | x.1 ∈ P ∧ x.2 = (Free.none : Free ι)}

/-- A postcondition, for parts that have no lock. -/
def upPost (ι : Type u) (Q : Set (X × W)) : Set (X × (W × Free ι)) :=
  {p | (p.1, p.2.1) ∈ Q ∧ p.2.2 = (Free.none : Free ι)}

/-! ## Locks from a family of pairs of actions -/

section Family

open Classical in
/-- Which lock an action is of, for a family of pairs of actions. -/
noncomputable def famOp (acq rel : ι → S.Act) (a : S.Act) : Option (LockOp ι) :=
  if h : ∃ i, a = acq i then some (.acq (Classical.choose h))
  else if h : ∃ i, a = rel i then some (.rel (Classical.choose h)) else none

/-- The results that an action may have, for a family of pairs of actions. -/
def famOk (acq rel : ι → S.Act) (okA : ∀ i, S.R (acq i) → Prop) (okR : ∀ i, S.R (rel i) → Prop)
    (a : S.Act) (b : S.R a) : Prop :=
  (∀ i, a = acq i → ∃ b' : S.R (acq i), HEq b b' ∧ okA i b') ∧
    (∀ i, a = rel i → ∃ b' : S.R (rel i), HEq b b' ∧ okR i b')

end Family

end Machine

end SSA
