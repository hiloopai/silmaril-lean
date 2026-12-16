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

/-- A used address has one initial allocation marker. A deletion, if
present, is the last message. This excludes reuse within a history. -/
def Log.lifetime (j : Log A) : Prop :=
  j = .empty ∨ ∃ a W, j.msgs.msg a = some (.allocated, W) ∧
    ∀ t p V, j.msgs.msg t = some (p, V) →
      a ≤ t ∧ (p = .allocated → t = a) ∧ (p = .deleted → t = j.na)

/-- Invariants of the reference fragment, including publications of
messages which have already disappeared from the compact memory. -/
structure WellFormed (J : Archive A) : Prop where
  bound : ∀ x, (J x).bounded
  life : ∀ x, (J x).lifetime
  publication : ∀ x t p W, (J x).msgs.msg t = some (p, W) →
    0 < t ∧ W.ts x = t ∧ Justified J W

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

/-! ## Finite schedules of memory actions -/

variable {I : Type} [DecidableEq I]

/-- A fork only copies the view to a fresh thread ID. There is no program syntax. -/
inductive Label (I A : Type) where
  | act (i : I) (e : Event A)
  | fork (parent child : I)

/-- The single location whose history the action inspects or changes. -/
def Event.address : Event A → A
  | .read x _ | .write x _ | .alloc x _ | .free x => x

/-- During initialization, nobody acts as the allocating thread, forks
from or into its slot, or accesses the new location. -/
def Label.independent (i : I) (x : A) : Label I A → Prop
  | .act j e => j ≠ i ∧ e.address ≠ x
  | .fork j k => j ≠ i ∧ k ≠ i

/-- A condition on the observed list, independent of either execution. -/
inductive FreshTrace : Finset A → List (Label I A) → Finset A → Prop where
  | nil {D} : FreshTrace D [] D
  | act {D E i e es} : Event.allowed D e → FreshTrace (e.reserve D) es E →
      FreshTrace D (.act i e :: es) E
  | fork {D E i j es} : FreshTrace D es E → FreshTrace D (.fork i j :: es) E

abbrev Table (I A : Type) := FMap I (RA.View A)

/-- The two tables have the same thread IDs and related views at each ID. -/
structure Tables (J : Archive A) (T S : Table I A) : Prop where
  absent : ∀ i, T.val i = none ↔ S.val i = none
  present : ∀ {i U V}, T.val i = some U → S.val i = some V → Views J U V

/-- Schedule memory actions by thread ID. Each action uses the saved view,
and updates just that entry. Fork is the view rule of Fig. 2. -/
inductive Trace {M : Type} (step : M → RA.View A → Event A → M → RA.View A → Prop) :
    M → Table I A → List (Label I A) → M → Table I A → Prop where
  | nil {m T} : Trace step m T [] m T
  | act {m T i V e n W es r R} : T.val i = some V → step m V e n W →
      Trace step n (T.insert i W) es r R → Trace step m T (.act i e :: es) r R
  | fork {m T i j V es r R} : T.val i = some V → T.val j = none →
      Trace step m (T.insert j V) es r R → Trace step m T (.fork i j :: es) r R

/-- An existential successful prefix followed by the specified faulting access.
A read's value field is ignored by both fault predicates. -/
def ReachesFault {M : Type} (step : M → RA.View A → Event A → M → RA.View A → Prop)
    (fault : M → RA.View A → Event A → Prop) (m : M) (T : Table I A)
    (es : List (Label I A)) (i : I) (e : Event A) : Prop :=
  ∃ n S V, Trace step m T es n S ∧ S.val i = some V ∧ fault n V e

end
end SSA.RAF
