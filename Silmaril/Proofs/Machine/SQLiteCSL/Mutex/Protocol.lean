module

public import Silmaril.Machine.SQLiteCSL.Mutex.Defs

public section
namespace Silmaril.Proofs.Machine.SQLiteCSL.Mutex

open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation
open Silmaril.Logic.Separation.FirstOrder
open Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
open Silmaril.Machine.SQLiteCSL.Mutex

variable {V : Type} (l : Lock V) (L : Set (Store V)) (t : Nat)

private theorem agrees {n : Nat} {o : Owner} {w : Store V}
    (hw : w ∈ (resource V).sep (ticket l t n) {gates l o}) : n = depth o t := by
  obtain ⟨_, _, j, rfl, rfl⟩ := hw
  have h := j (l.base + Nat.pair t n)
  simp [SlotJoin, gates, FirstOrder.singleton] at h
  exact h.1

private theorem close (o : Owner) :
    (resource V).sep (ticket l t (depth o t)) {gates l o} = {gates l o (some t)} := by
  let k := l.base + Nat.pair t (depth o t)
  have j : Join (FirstOrder.singleton k l.mark) (gates l o) (gates l o (some t)) := by
    intro x
    by_cases e : x = k
    · subst x
      simp [k, FirstOrder.singleton, SlotJoin, gates]
    · refine .inl ⟨by simp [FirstOrder.singleton, e], ?_⟩
      unfold gates
      generalize hp : Nat.unpair (x - l.base) = p
      have eq := Nat.pair_eq_of_unpair_eq hp
      obtain ⟨u, n⟩ := p
      change Nat.pair u n = x - l.base at eq
      by_cases h : t = u
      · subst u
        by_cases g : n = depth o t
        · subst n
          have : ¬ l.base ≤ x := by unfold k at e; omega
          simp [this]
        · simp [g]
      · simp [h]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, _, g, rfl, rfl⟩
    exact (resource V).functional g j
  · rintro _ rfl
    exact ⟨_, _, j, rfl, rfl⟩

private theorem closed_eq {o o' : Owner} (h : ∀ u ≠ t, depth o u = depth o' u) :
    gates l o (some t) = gates l o' (some t) := by
  funext x
  unfold gates
  generalize Nat.unpair (x - l.base) = p
  by_cases e : p.1 = t
  · simp [e]
  · simp [h _ e]

private theorem shuffle (R : Resource) (a b c d e : Set R.carrier) :
    R.sep (R.sep (R.sep a b) c) (R.sep d e) = R.sep (R.sep a d) (R.sep (R.sep b e) c) := by
  have swap (x y z : Set R.carrier) : R.sep x (R.sep y z) = R.sep y (R.sep x z) := by
    rw [← R.sep_assoc, R.sep_comm x y, R.sep_assoc]
  simp only [R.sep_assoc]
  rw [swap c d, swap b d, R.sep_comm c e]

private theorem move {n m : Nat} {op : Op} {P Q : Set (Store V)}
    (check : ∀ (s : State Nat) (o : Owner), s.slot l.key = slot l.kind o → n = depth o t →
      step (.locking true) true s t op = .blocked ∨
      ∃ r e o', step (.locking true) true s t op = .done r e ∧
        e.apply.slot l.key = slot l.kind o' ∧ m = depth o' t ∧
        (∀ u ≠ t, depth o u = depth o' u) ∧
        (resource V).sep P (payload L o) = (resource V).sep Q (payload L o')) :
    (call V t op).Triple (bank l L) ((resource V).sep (ticket l t n) P)
      (fun _ => (resource V).sep (ticket l t m) Q) := by
  apply Process.atomic_iff.mpr
  rintro s F w ⟨a, b, j, ha, o, hs, hb⟩
  let R := resource V
  have hw : w ∈ R.sep (R.sep (R.sep (ticket l t n) P) F) (R.sep {gates l o} (payload L o)) :=
    ⟨a, b, j, ha, hb⟩
  erw [shuffle (resource V)] at hw
  have hn : n = depth o t := by
    obtain ⟨_, _, _, h, _⟩ := hw
    exact agrees l t h
  rcases check s o hs hn with e | ⟨r, d, o', e, hs', hm, others, pay⟩
  · simp [e, bad]
  · refine ⟨by simp [e, bad], ?_⟩
    rintro _ _ ⟨rfl, _, _, h, rfl⟩
    rw [e] at h
    cases h
    dsimp only [R] at hw
    erw [hn, close, closed_eq l t others, ← close l t o', ← hm, pay, ← shuffle (resource V)] at hw
    obtain ⟨a', b', j', ha', hb'⟩ := hw
    exact ⟨a', b', j', ha', o', hs', hb'⟩

theorem first :
    (enter l t).Triple (bank l L) (ticket l t 0)
      (fun _ => (resource V).sep (ticket l t 1) L) := by
  erw [← (resource V).emp_sep (ticket l t 0), (resource V).sep_comm {(resource V).unit}]
  apply move
  rintro s (_ | ⟨u,n⟩) hs hn
  · right
    refine ⟨(), .acquire l.key l.kind hs, some (t,0), ?_, ?_, by simp [depth],
      fun u h => by simp [depth, Ne.symm h], (resource V).sep_comm _ _⟩
    · simp only [step, acquire, Op.Reply]
      split <;> grind [Silmaril.Machine.SQLiteCSL.Mutex.slot]
    · simp [Silmaril.Machine.SQLiteCSL.Mutex.slot, Edit.apply, State.put]
  · left
    have hne : u ≠ t := by intro e; simp [depth, e] at hn
    simp only [step, acquire]
    split <;> simp_all [Silmaril.Machine.SQLiteCSL.Mutex.slot]

private theorem held {o : Owner} {n : Nat} (h : n + 1 = depth o t) : o = some (t,n) := by
  rcases o with _ | ⟨u,m⟩
  · simp [depth] at h
  · by_cases g : u = t <;> simp_all [depth]

theorem last :
    (Silmaril.Machine.SQLiteCSL.Mutex.leave l t).Triple (bank l L)
      ((resource V).sep (ticket l t 1) L) (fun _ => ticket l t 0) := by
  erw [← (resource V).emp_sep (ticket l t 0), (resource V).sep_comm {(resource V).unit}]
  apply move
  intro s o hs hn
  have eq := held t (n := 0) hn
  subst o
  right
  refine ⟨(), .release l.key l.kind hs, none, ?_, ?_, rfl,
    fun u h => by simp [depth, Ne.symm h], (resource V).sep_comm _ _⟩
  · simp only [step, Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.leave, Op.Reply]
    split <;> grind [Silmaril.Machine.SQLiteCSL.Mutex.slot]
  · simp [Silmaril.Machine.SQLiteCSL.Mutex.slot, Edit.apply, State.put]

theorem reenter (h : l.kind = .dynamic true) (n : Nat) (P : Set (Store V)) :
    (enter l t).Triple (bank l L) ((resource V).sep (ticket l t (n+1)) P)
      (fun _ => (resource V).sep (ticket l t (n+2)) P) := by
  apply move
  intro s o hs hn
  have eq := held t hn
  subst o
  rw [h] at hs
  right
  refine ⟨(), .depth l.key n (n+1) hs, some (t,n+1), ?_, ?_, by simp [depth],
    fun u g => by simp [depth, Ne.symm g], rfl⟩
  · simp only [step, acquire, Op.Reply]
    split <;> grind [Silmaril.Machine.SQLiteCSL.Mutex.slot]
  · simp [Silmaril.Machine.SQLiteCSL.Mutex.slot, Edit.apply, State.put, h]

theorem unwind (h : l.kind = .dynamic true) (n : Nat) (P : Set (Store V)) :
    (Silmaril.Machine.SQLiteCSL.Mutex.leave l t).Triple (bank l L)
      ((resource V).sep (ticket l t (n+2)) P) (fun _ => (resource V).sep (ticket l t (n+1)) P) := by
  apply move
  intro s o hs hn
  have eq := held t (n := n+1) hn
  subst o
  rw [h] at hs
  right
  refine ⟨(), .depth l.key (n+1) n hs, some (t,n), ?_, ?_, by simp [depth],
    fun u g => by simp [depth, Ne.symm g], rfl⟩
  · simp only [step, Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.leave, Op.Reply]
    split <;> try grind [Silmaril.Machine.SQLiteCSL.Mutex.slot]
    rename_i k u m h₀ h₁ he
    have no := h₁ n
    grind [Silmaril.Machine.SQLiteCSL.Mutex.slot]
  · simp [Silmaril.Machine.SQLiteCSL.Mutex.slot, Edit.apply, State.put, h]

theorem guarded {P Q : Set (Store V)} {body : Process (resource V) (State Nat) Unit}
    (hb : body.Triple (bank l L) ((resource V).sep (ticket l t 1) ((resource V).sep L P))
      (fun _ => (resource V).sep (ticket l t 1) ((resource V).sep L Q))) :
    (critical l t body).Triple (bank l L) ((resource V).sep (ticket l t 0) P)
      (fun _ => (resource V).sep (ticket l t 0) Q) := by
  erw [← (resource V).sep_assoc, ← (resource V).sep_assoc] at hb
  exact ((first l L t).frame P).seq (hb.seq ((last l L t).frame Q))

theorem body_ticket {P Q : Set (Store V)} {body : Process (resource V) (State Nat) Unit}
    (n : Nat) (hb : body.Triple (bank l L) P (fun _ => Q)) :
    body.Triple (bank l L) ((resource V).sep (ticket l t n) P)
      (fun _ => (resource V).sep (ticket l t n) Q) := by
  erw [(resource V).sep_comm (ticket l t n) P, (resource V).sep_comm (ticket l t n) Q]
  exact hb.frame (ticket l t n)

theorem initial {s : State Nat} {P : Set (Store V)} {w : Store V}
    (idle : s.slot l.key = .idle l.kind) (hw : w ∈ (resource V).sep P L)
    (bound : ∀ x ≥ l.base, w x = none) :
    ∃ v, v ∈ (resource V).sep ((resource V).sep (ticket l t 0) P) (bank l L s) := by
  let a := gates l none (some t)
  have j : Join a w (merge a w) := by
    intro x
    by_cases e : l.base ≤ x
    · exact .inr ⟨bound x e, by simp [merge, bound x e]⟩
    · have g : a x = none := by simp [a, gates, e]
      exact .inl ⟨g, by simp [merge, g]⟩
  let R := resource V
  have g : merge a w ∈ R.sep (R.sep (ticket l t (depth none t)) {gates l none})
      (R.sep (R.sep P L) {R.unit}) := by
    erw [close, R.sep_comm (R.sep P L), R.emp_sep]
    exact ⟨_, _, j, rfl, hw⟩
  erw [← shuffle R, R.sep_comm (R.sep (ticket l t _) P) {R.unit}, R.emp_sep] at g
  obtain ⟨_, _, k, ha, hb⟩ := g
  exact ⟨_, _, _, k, ha, none, idle, hb⟩

theorem handler_step {S A : Type} {vis : Silmaril.Machine.MemInterface.V2.Sail.Mutex.Visibility Nat S A}
    {a b : Joint S Nat A} {op : Op} {r e} (k : Nat)
    (dom : op = .enter (some k) ∨ op = .leave (some k))
    (h : extra (.locking true) vis t op r e a b) (w : Store V) :
    (call V t op).step false a.2.1 w true b.2.1 w := by
  obtain ⟨available, d, hd, _, hu, _⟩ := h
  refine ⟨rfl, rfl, rfl, r, d, ?_, hu⟩
  rcases dom with rfl | rfl <;> exact hd

theorem protocol_step {s u : State Nat} {w w' : Store V} {op : Op}
    (h : (call V t op).step false s w true u w')
    (c : Silmaril.SSA.MemoryDialects.Control) (live : (c.thread t).live) :
    ∃ r d, step (.locking true) true s t op = .done r d ∧ u = d.apply ∧
      match Dialect.lifecycle d with
      | none => Dialect.control c u = Dialect.control c s
      | some act => (Dialect.control c s).step t act = .ok (Dialect.control c u) := by
  obtain ⟨_, _, _, r, d, h, rfl⟩ := h
  exact ⟨r, d, h, rfl, Dialect.protocol c live d⟩

theorem owner {n : Nat} {s : State Nat} {P F : Set (Store V)} {w : Store V}
    (hw : w ∈ (resource V).sep ((resource V).sep ((resource V).sep (ticket l t (n+1)) P) F)
      (bank l L s)) : s.slot l.key = .held l.kind t n := by
  obtain ⟨a, b, j, ha, o, hs, hb⟩ := hw
  let R := resource V
  have g : w ∈ R.sep (R.sep (R.sep (ticket l t (n+1)) P) F)
      (R.sep {gates l o} (payload L o)) := ⟨a, b, j, ha, hb⟩
  erw [shuffle R] at g
  obtain ⟨_, _, _, h, _⟩ := g
  rw [held t (agrees l t h)] at hs
  exact hs

end Silmaril.Proofs.Machine.SQLiteCSL.Mutex
