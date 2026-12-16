module

public import Silmaril.SSA.Krishnaswami.Par.Lock.Thms
public import Silmaril.SSA.Krishnaswami.Par.Spawn.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Part1.Thms

/-! # Neel Krishnaswami's two-lock example, §10.12 -/

@[expose] public section

namespace Silmaril.SSA.SpawnLaws.LockOrder

open _root_.SSA Nom SepAlg Machine

attribute [local instance] Machine.instNominalPUnit

/-- Two locks. The extra kind is the two-way scheduler choice. -/
abbrev sig : ActSig := ⟨Option (LockOp Bool), fun _ => PUnit, fun _ => PUnit ⊕ PUnit⟩

/-- The locks guard the empty resource. Locally every operation preserves memory. -/
def base : Machine ℕ sig (Heap ℕ) :=
  ⟨fun _ w => some {o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨
    o = Res.mk ∅ (Sum.inr PUnit.unit, w)}⟩

def locks : base.Locks Bool where
  op a := a.kind
  ok _ b := b = .inl .unit
  R _ := {emp}
  hacq := by
    rintro a i _ _ rfl h _ w rfl j
    cases join_func j (join_emp h)
    exact ⟨_, rfl, Or.inl rfl⟩
  hrel := fun _ _ _ h _ => ⟨emp, h, rfl, join_emp h, fun _ e => e.symm ▸ ⟨_, rfl, Or.inl rfl⟩⟩

/-- The actual global lock machine controls availability and blocking. -/
abbrev machine := Machine.lockMachine locks

def chooser : base.Sched where
  ch := ⟨none, .unit⟩
  l := .inl .unit
  r := .inr .unit
  ne := Sum.inl_ne_inr
  fix_ch := fun _ => rfl
  fix_res := fun _ b => by cases b <;> rfl
  step_eq := fun _ => rfl

def sch : machine.Sched := chooser.lock locks rfl

def state (F : Finset Bool) : Heap ℕ × Free Bool := (emp, Free.some F)

def action (op : LockOp Bool) : sig.Act := ⟨some op, .unit⟩

/-- Straight-line actions, ignoring acknowledgments and returning the supplied result. -/
noncomputable def script {X : Type} (x : X) : List (LockOp Bool) → Tree sig.R X
  | [] => Tree.ret x
  | a :: l => _root_.SSA.Tree.node (action a) fun _ => script x l

/-- Acquire in the indicated order and release in reverse order. -/
def sectionOps (i : Bool) : List (LockOp Bool) := [.acq i, .acq (!i), .rel (!i), .rel i]

noncomputable def critical (i : Bool) := script PUnit.unit (sectionOps i)

/-- The continuation after acquiring the first lock. -/
noncomputable def waiting (i : Bool) := script PUnit.unit [.acq (!i), .rel (!i), .rel i]

noncomputable def serialPair (i : Bool) :=
  (critical i).bind fun x => (critical (!i)).bind fun y => Tree.ret (x, y)

/-- Availability after a successful operation. No next set means blocked. -/
def advance (F : Finset Bool) : LockOp Bool → Option (Finset Bool)
  | .acq i => if i ∈ F then some (F.erase i) else none
  | .rel i => some (insert i F)

def run : List (LockOp Bool) → Finset Bool → Option (Finset Bool)
  | [], F => some F
  | a :: l, F => (advance F a).bind (run l)

/-- With both locks held, give up this lock and wait for the other. -/
noncomputable def exchange (i : Bool) := script PUnit.unit [.rel i, .acq (!i)]

noncomputable def serialExchange (i : Bool) :=
  (exchange i).bind fun x => (exchange (!i)).bind fun y => Tree.ret (x, y)

end Silmaril.SSA.SpawnLaws.LockOrder
