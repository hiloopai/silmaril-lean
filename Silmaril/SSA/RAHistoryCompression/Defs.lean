module

public import Silmaril.SSA.KrishnaswamiB387.RA.Act.Thms

/-!
# Non-atomic message histories for Neel Krishnaswami's RA-F question

New definitions for the memory actions in `ssa-v2` at `b387723`.
The compact side is `RAV.mach`. The other side specializes the
non-atomic rules of Kaiser et al., ECOOP 2017, Fig. 2 and p. 17:25.
See `docs/projects/compilers/ssa-v2/comparisons/ra-f.md`.
-/

@[expose] public section

namespace SSA.RAF

open Nom
variable {A : Type}

/-- Allocation and deallocation are distinguished from ordinary stored values. -/
inductive Payload (A : Type) where
  | allocated
  | data (v : Val A)
  | deleted

/-- All messages at a location, indexed by time, and the last non-atomic timestamp. -/
structure Log (A : Type) where
  msgs : RA.Hist A (Payload A)
  na : ℕ

def Log.empty : Log A := ⟨.empty, 0⟩

def Log.tip (j : Log A) := j.msgs.msg j.na

def Log.dead (j : Log A) : Prop := ∃ W, j.tip = some (.deleted, W)

def Log.live (j : Log A) : Prop := ∃ v W, j.tip = some (.data v, W)

def Log.bounded (j : Log A) : Prop := ∀ t, j.msgs.msg t ≠ none → t ≤ j.na

/-- Both inequalities in Read-na matter. A view ahead of the log cannot read. -/
def Log.reads (j : Log A) (seen : ℕ) (v : Val A) (W : RA.View A) : Prop :=
  ∃ t, j.msgs.msg t = some (.data v, W) ∧ seen ≤ t ∧
    ∀ s, j.msgs.msg s ≠ none → s ≤ seen

/-- Write-na at a positive timestamp. The last condition implies disjointness. -/
def Log.writes (j : Log A) (seen t : ℕ) : Prop :=
  0 < t ∧ j.na ≤ seen ∧ ∀ s, j.msgs.msg s ≠ none → s < t

abbrev Archive (A : Type) := A → Log A

/-- Nonzero coordinates name actual messages whose publications are included in the view. -/
def Justified (J : Archive A) (U : RA.View A) : Prop :=
  ∀ x, U.ts x ≠ 0 → ∃ p W, (J x).msgs.msg (U.ts x) = some (p, W) ∧ W ≤ U

/-- Keep bottom fixed and leave room below the first data message for allocation. -/
def stamp (t : ℕ) : ℕ := if t = 0 then 0 else t + 1

/-- Deallocation permanently retires a coordinate. Only its reference clock advances. -/
structure Views (J : Archive A) (U V : RA.View A) : Prop where
  justified : Justified J U
  clock : ∀ x, ¬(J x).dead → U.ts x = stamp (V.ts x)

/-- One location at a boundary between memory actions. An allocation marker
can occur in the past but never as the latest message at a boundary. -/
inductive CellMatch (J : Archive A) (j : Log A) (c : Option (Excl (RAV.Hist A))) : Prop where
  | vacant : j = .empty → c = none → CellMatch J j c
  | retired : j.dead → c = none → CellMatch J j c
  | current {t : ℕ} {v : Val A} {W Z : RA.View A} (ht : 0 < t) :
      j.na = t + 1 → j.tip = some (.data v, W) → Views J W Z →
      c = some ⟨.one t ht (v, Z)⟩ → CellMatch J j c

/-- Old messages and tombstones survive. This transports views of idle threads. -/
structure Extends (J K : Archive A) : Prop where
  keeps : ∀ x t, (J x).msgs.msg t ≠ none → (K x).msgs.msg t = (J x).msgs.msg t
  retired : ∀ x, (J x).dead → (K x).dead

/-- Only data, locations and the kind of access are observed. -/
inductive Event (A : Type) where
  | read (x : A) (v : Val A)
  | write (x : A) (v : Val A)
  | alloc (x : A) (v : Val A)
  | free (x : A)

variable [DecidableEq A]

/-- Record the writing thread's updated view. The caller checks timestamp freshness. -/
def push (J : Archive A) (U : RA.View A) (x : A) (t : ℕ) (p : Payload A) : Archive A :=
  Function.update J x ⟨(J x).msgs.add t (p, U.set x t), t⟩

/-- An uninterrupted allocation marker followed by the initializing write. -/
def initAt (J : Archive A) (U : RA.View A) (x : A) (a t : ℕ) (v : Val A) : Archive A :=
  push (push J U x a .allocated) (U.set x a) x t (.data v)

/-- The successful non-atomic memory actions of the reference fragment.
Each allocation is a pair of consecutive writes to a never-used location. -/
inductive FullStep (J : Archive A) (U : RA.View A) :
    Event A → Archive A → RA.View A → Prop where
  | read {x v W} : (J x).live → (J x).reads (U.ts x) v W →
      FullStep J U (.read x v) J (U ⊔ W)
  | write {x v t} : (J x).live → (J x).writes (U.ts x) t →
      FullStep J U (.write x v) (push J U x t (.data v)) (U.set x t)
  | free {x t} : (J x).live → (J x).writes (U.ts x) t →
      FullStep J U (.free x) (push J U x t .deleted) (U.set x t)
  | alloc {x a t v} : J x = .empty → (J x).writes (U.ts x) a →
      (push J U x a .allocated x).writes ((U.set x a).ts x) t →
      FullStep J U (.alloc x v) (initAt J U x a t v) ((U.set x a).set x t)

/-- Coalesce invalid accesses and the two race conditions of Fig. 2.
Invalid allocation choices are excluded by freshness, never treated as faults. -/
def FullFault (J : Archive A) (U : RA.View A) : Event A → Prop
  | .read x _ => ¬(J x).live ∨ U.ts x < (J x).na ∨
      ∃ t, (J x).msgs.msg t ≠ none ∧ U.ts x < t
  | .write x _ | .free x => ¬(J x).live ∨ U.ts x < (J x).na
  | .alloc .. => False

variable [Infinite A]
noncomputable section

/-- A finite reserve includes retired locations and names mentioned by the compact memory. -/
structure Related (D : Finset A) (J : Archive A) (m : RAV.Mem A) : Prop where
  bound : ∀ x, (J x).bounded
  cell : ∀ x, CellMatch J (J x) (m.val x)
  unused : ∀ x, x ∉ D → J x = .empty
  names : supp (𝔸 := A) m ⊆ D

/-- Allocations avoid previously reserved names as well as the initializer. -/
def Event.allowed (D : Finset A) : Event A → Prop
  | .alloc x v => x ∉ D ∧ x ∉ supp (𝔸 := A) v
  | _ => True

/-- Conservatively reserve even pointer-valued data after overwriting or freeing. -/
def Event.reserve (D : Finset A) : Event A → Finset A
  | .alloc x v | .write x v => insert x (D ∪ supp v)
  | _ => D

open SSA.Std (SEOpD16)

/-- Membership in the actual SSA action result, with the named allocation representative. -/
def CompactStep (m : RAV.Mem A) (V : RA.View A) (e : Event A)
    (n : RAV.Mem A) (Z : RA.View A) : Prop :=
  match e with
  | .read x v => ∃ O, (RAV.mach A).step ⟨SEOpD16.read, (x, V)⟩ m = some O ∧
      Res.mk ∅ ((v, Z), n) ∈ O
  | .write x v => ∃ O, (RAV.mach A).step ⟨SEOpD16.write, ((x, v), V)⟩ m = some O ∧
      Res.mk ∅ ((PUnit.unit, Z), n) ∈ O
  | .alloc x v => ∃ O, (RAV.mach A).step ⟨SEOpD16.alloc, (v, V)⟩ m = some O ∧
      Res.mk {x} ((x, Z), n) ∈ O
  | .free x => ∃ O, (RAV.mach A).step ⟨SEOpD16.free, (x, V)⟩ m = some O ∧
      Res.mk ∅ ((PUnit.unit, Z), n) ∈ O

/-- A fault is the machine's `none`, independent of any claimed read result. -/
def CompactFault (m : RAV.Mem A) (V : RA.View A) : Event A → Prop
  | .read x _ => (RAV.mach A).step ⟨SEOpD16.read, (x, V)⟩ m = none
  | .write x v => (RAV.mach A).step ⟨SEOpD16.write, ((x, v), V)⟩ m = none
  | .alloc _ v => (RAV.mach A).step ⟨SEOpD16.alloc, (v, V)⟩ m = none
  | .free x => (RAV.mach A).step ⟨SEOpD16.free, (x, V)⟩ m = none

end
end SSA.RAF
