module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Scene

/-! # Extracting the finite observations used to separate response tests -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg HavocIndependence HavocDerivations
variable {𝔸 X Y : Type} [DecidableEq 𝔸] {s t : State 𝔸}

def Reaches (f : Cmd 𝔸 X) (s t : State 𝔸) := ∃ d x, (f s).out d (x, t)

theorem reaches_seq (f : Cmd 𝔸 X) (g : X → Cmd 𝔸 Y) :
    Reaches (seq f g) s t ↔ ∃ u d x, (f s).out d (x, u) ∧ Reaches (g x) u t := by
  constructor
  · rintro ⟨_, y, a, b, ⟨x, u⟩, j, k, _⟩
    exact ⟨u, a, x, j, b, y, k⟩
  · rintro ⟨u, a, x, j, b, y, k⟩
    exact ⟨_, y, a, b, (x, u), j, k, rfl⟩

variable [Infinite 𝔸]
namespace Scene
variable (b : Scene 𝔸) (n : Size) (a : Instruction)

def reset := seq (run false (giveOut (b.family n))) fun _ => run false (takeIn (b.family n))

def call := run (tick a.code) (act a.code ((model 𝔸).val a.arg b.env))

def read (m : Record 𝔸) : Option (Snapshot 𝔸) :=
  match n with
  | .one => (m.stack b.i).head?.join
  | .two => m.first

theorem reset_out (h : Reaches (b.reset n) s t) (key : s.2.log.key = b.k) :
    t.2.log.key = b.k ∧ b.read n t.2.log =
      (match n with
       | .one => some (s.2.log.snap s.2.heap)
       | .two => s.2.log.first.orElse (fun _ => some (s.2.log.snap s.2.heap))) := by
  obtain ⟨u, _, _, ⟨_, _, _, _, ⟨_, v, p, j⟩, l⟩, _, _, _, _, _, _, ⟨w, q, k, _⟩, r⟩ :=
    (reaches_seq ..).mp h
  dsimp at l r
  rw [added j] at l
  rw [added k] at r
  have v' := (b.positions n p).2
  have w' := (b.positions n q).1
  have e : u.2.heap.val b.k = s.2.heap.val b.k := by
    cases f : u.2.heap.val b.k with
    | some z => exact (Heap.join_val (join_comm j) f).symm
    | none =>
      by_contra! i
      have q := (s.2.heap.hdom _).mpr (Ne.symm i)
      rw [Heap.join_dom j, Finset.mem_union] at q
      exact q.elim v' (fun p => (u.2.heap.hdom _).mp p f)
  have z : u.2.log.snap u.2.heap = s.2.log.snap s.2.heap := by
    simp [l, Record.snap, Record.pop, key, v', e]
  refine ⟨by rw [r, l]; exact key, ?_⟩
  rw [r]
  cases n
  · simp [read, Record.add, Record.push, b.flex, w', z]
  · simp only [read, Record.add, Record.push, Record.note, b.barrier, ↓reduceIte, z]
    rw [l]; rfl

theorem reset_exists (known : s.1.Knows s.2.heap)
    (part : ∃ w, Join (b.foot n) w s.2.heap) : ∃ t, Reaches (b.reset n) s t := by
  obtain ⟨w, j⟩ := part
  obtain ⟨E, i⟩ := s.1.next
  obtain ⟨F, k⟩ := E.next
  obtain ⟨B, x, h, p, q⟩ := supply (P := b.family n) k (((known_join j).mp known).2.up i)
    ⟨(), _, b.member n, _, join_comm j⟩
  let m := s.2.log.pop (s.2.heap.dom \ w.dom)
  let l := m.add (h.dom \ w.dom) w (Barrier (b.family n)) (Flexible (b.family n))
  refine ⟨(F, ⟨h, l⟩), (reaches_seq ..).mpr ⟨(E, ⟨w, m⟩), false, (), ?_, false, x, ?_⟩⟩
  · exact ⟨rfl, i, ∅, World.empty, ⟨rfl, _, b.member n, j⟩, rfl⟩
  · exact ⟨rfl, k, B, p, q, rfl⟩

theorem call_out (h : Reaches (b.call a) s t) :
    t.2.log.key = s.2.log.key ∧ b.read n t.2.log = b.read n s.2.log := by
  obtain ⟨_, x, _, _, _, _, _, l⟩ := h
  dsimp at l
  rw [l]
  cases a <;> cases n <;>
    simp [Instruction.code, Instruction.arg, env, y, Model.val, Model.var, read,
      change, Record.tick, Record.pop, b.ik]

end Scene
end SSA.HeapTest.Refill
