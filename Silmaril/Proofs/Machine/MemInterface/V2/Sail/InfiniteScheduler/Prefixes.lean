module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

theorem chain {S : Type} {I : Nat → S → Prop} {R : Nat → S → S → Prop} {s : S}
    (init : I 0 s) (grow : ∀ n x, I n x → ∃ y, I (n + 1) y ∧ R n x y) :
    ∃ f : Nat → S, f 0 = s ∧ (∀ n, I n (f n)) ∧ ∀ n, R n (f n) (f (n + 1)) := by
  let next (n : Nat) (x : {v // I n v}) : {v // I (n + 1) v} :=
    ⟨(grow n x.val x.property).choose, (grow n x.val x.property).choose_spec.1⟩
  let f : (n : Nat) → {v // I n v} := Nat.rec ⟨s, init⟩ next
  exact ⟨fun n => (f n).val, rfl, fun n => (f n).property,
    fun n => (grow n (f n).val (f n).property).choose_spec.2⟩

theorem scheduled_prefix (h : ControlPath root q k) (n : Nat) :
    Scheduled root (q 0) (visible k n) (q n) := by
  refine ⟨ticks k n, ?_, rfl⟩
  induction n with
  | zero => exact .refl
  | succ n ih => exact Cslib.LTS.MTr.stepR _ ih (h n)

private theorem events (xs bs : List Tick) :
    Visible.events (xs ++ bs) = Visible.events xs ++ Visible.events bs := by
  induction xs with
  | nil => rfl
  | cons z _ ih => cases z <;> simp [Visible.events, ih]

theorem visible_next (k : Nat → Tick) (n : Nat) :
    visible k (n + 1) = visible k n ++ Visible.events [k n] := by
  exact events _ _

theorem memory_prefix {S : Type} {step : S → Action Nat → S → Prop} {s : Nat → S}
    (h : Follows step k s) (n : Nat) : Execution step (s 0) (visible k n) (s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [visible_next]
    have go := h n
    cases e : k n <;> rw [e] at go
    · simpa [Visible.events, show s (n + 1) = s n from go] using ih
    · exact Silmaril.Memory.Execution.append ih (.cons go (.nil _))
    · exact go.elim

private theorem det {a : Action Nat} {s u v : Mem}
    (h : Protocol.step s a u) (g : Protocol.step s a v) : u = v := by
  cases a with
  | sync => exact h.trans g.symm
  | mem => cases h <;> cases g <;> rfl

private theorem strip {xs ys : List (Action Nat)} {s u v : Mem}
    (h : Execution Protocol.step s xs u) (g : Execution Protocol.step s (xs ++ ys) v) :
    Execution Protocol.step u ys v := by
  induction h with
  | nil => exact g
  | cons a _ ih =>
    cases g with
    | cons b tail => rw [← det a b] at tail; exact ih tail

theorem sc_of_cuts (ctl : ControlPath root q k)
    (cuts : ∀ n, Execution Protocol.step (m 0) (visible k n) (m n)) :
    Follows Protocol.step k m := by
  intro n
  have ctrl := ctl n
  have long := cuts (n + 1)
  rw [visible_next] at long
  have last := strip (cuts n) long
  cases e : k n with
  | env => rw [e] at ctrl; exact ctrl.1.2.elim
  | silent =>
    rw [e] at last
    have same {u v : Mem} (h : Execution (Protocol.step (T := Nat)) u [] v) : v = u := by
      cases h; rfl
    exact same last
  | effect =>
    rw [e] at last
    have one {u v : Mem} {a : Action Nat} (h : Execution Protocol.step u [a] v) :
        Protocol.step u a v := by cases h with | cons st tail => cases tail; exact st
    exact one last

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
