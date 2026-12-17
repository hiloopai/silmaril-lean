module

public import Silmaril.SSA.Krishnaswami.Std.Thr.Defs
public import Silmaril.SSA.RoundNames.Receipt.Defs
public import Silmaril.SSA.RoundNames.Guard.Defs

/-! Applications of Neel Krishnaswami's (F) and (V) to standard SC
payloads. These operations change heap values in designated slots.
They neither run a thread nor change any formula or table key. -/

@[expose] public section
namespace SSA.Pool.RoundNames.PayloadSwap
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

abbrev Payload (A : Type) := Part A (Heap A) (Std.Fml A)
abbrev Table (A : Type) := Tbl A (Heap A) (Std.Fml A)

/-- Do not swap a stand-in back into the secret in a payload already clear of w. -/
noncomputable def replace (w v : A) (r : Payload A) : Payload A :=
  if w ∈ supp r then FinPerm.swap w v • r else r

/-- The test only constrains a payload that actually needs an edit. -/
def Admissible (w v : A) (Q : Std.Fml A) (r : Payload A) : Prop :=
  w ∈ supp r → w ∉ supp Q ∧ v ∉ supp r

/-- Transferable payloads, indexed by the native disjoint slot constructors. -/
def Holds (T : Table A) (i : Slot A) (Q : Std.Fml A) (r : Payload A) : Prop :=
  match i with
  | .lock a => T.lk.val a = some (Q, .free r)
  | .ent a => T.th.val a = some (Q, .stopped r)
  | _ => False

/-- Exactly the free and stopped slots in which a payload contains w.
Knowledge of w and occurrence in a key alone do not count. -/
noncomputable def sources (w : A) (T : Table A) : Finset (Slot A) := by
  classical
  exact (T.lk.dom.image .lock ∪ T.th.dom.image .ent).filter (fun i => ∃ Q r, Holds T i Q r ∧ w ∈ supp r)

/-- Choose any subset of slots. Other slots remain untouched. -/
def Eligible (w v : A) (K : Finset (Slot A)) (T : Table A) : Prop :=
  ∀ i ∈ K, ∀ Q r, Holds T i Q r → Admissible w v Q r

/-- Every transferable payload has a formula omitting the secret.
Held and running entries impose no condition. -/
def Flexible (w : A) (T : Table A) : Prop :=
  ∀ i Q r, Holds T i Q r → w ∉ supp Q

/-- Apply the substitution only in the designated slots. -/
noncomputable def atSlot (w v : A) (K : Finset (Slot A)) (i : Slot A) (r : Payload A) :=
  if i ∈ K then replace w v r else r

/-- Update values in a finite map without changing its domain. -/
def mapEntries {β : Type} (f : A → β → β) (m : FMap A β) : FMap A β where
  dom := m.dom
  val a := (m.val a).map (f a)
  hdom a := by rw [m.hdom]; cases m.val a <;> simp

/-- Simultaneous substitution at the original keys. Running and held
entries keep their status. All formula and level fields are untouched. -/
noncomputable def table (w v : A) (K : Finset (Slot A)) (T : Table A) : Table A where
  lk := mapEntries (fun a e => match e with
    | (Q, .free r) => (Q, .free (atSlot w v K (.lock a) r))
    | (Q, .held) => (Q, .held)) T.lk
  th := mapEntries (fun a e => match e with
    | (Q, .stopped r) => (Q, .stopped (atSlot w v K (.ent a) r))
    | (Q, .running) => (Q, .running)) T.th

/-- Read permission for a transferable payload. An outside lock share
can be obtained by opening guards. A thread handle must be in the
outside part itself. Use together with `Holds` and pool fit. -/
def Readable (T : Table A) (g : Payload A) (i : Slot A) : Prop :=
  match i with
  | .lock a => LockPath Std.Fml.sem a T g
  | .ent a => a ∈ g.2.1.dom
  | _ => False

end SSA.Pool.RoundNames.PayloadSwap
