module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Kernel
public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Record

/-! Composition on a heap with a record. Adapted from Cycles/Kernel. -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ans World Nom
variable {𝔸 X Y : Type} [DecidableEq 𝔸]

structure Tape (𝔸 : Type) [DecidableEq 𝔸] where
  heap : Heap 𝔸
  log : Record 𝔸

abbrev State (𝔸 : Type) [DecidableEq 𝔸] := World 𝔸 × Tape 𝔸
abbrev Cmd (𝔸 X : Type) [DecidableEq 𝔸] := State 𝔸 → Ans (X × State 𝔸)
abbrev Step (𝔸 X : Type) [DecidableEq 𝔸] := Finset 𝔸 → Tape 𝔸 → X → Tape 𝔸 → Prop

abbrev base (s : State 𝔸) : HeapTest.State 𝔸 := (s.1, s.2.heap)

def run (tick : Bool) (r : Step 𝔸 X) : Cmd 𝔸 X := fun s =>
  ⟨fun b y => b = tick ∧ s.1.Grows y.2.1 ∧ ∃ B, s.1.Binds y.2.1 B ∧ r B s.2 y.1 y.2.2, False⟩

def keep (x : X) : Step 𝔸 X := fun B w y h => B = ∅ ∧ y = x ∧ h = w

def pureC (x : X) : Cmd 𝔸 X := run false (keep x)

def seq (f : Cmd 𝔸 X) (g : X → Cmd 𝔸 Y) : Cmd 𝔸 Y := fun s => (f s).bind (fun y => g y.1 y.2)

def chain (r : Step 𝔸 X) (t : X → Step 𝔸 Y) : Step 𝔸 Y := fun B w y h =>
  ∃ A C x g, Disjoint A C ∧ B = A ∪ C ∧ r A w x g ∧ t x C g y h

theorem chain_run (r : Step 𝔸 X) (t : X → Step 𝔸 Y) (a b : Bool) :
    seq (run a r) (fun x => run b (t x)) = run (a || b) (chain r t) := by
  funext s
  ext
  · constructor
    · rintro ⟨_, _, ⟨x, E, g⟩, ⟨rfl, i, A, h, p⟩, ⟨rfl, j, C, k, q⟩, rfl⟩
      refine ⟨rfl, i.trans j, A ∪ C, ?_, A, C, x, g, ?_, rfl, p, q⟩
      · intro z hz
        rcases Finset.mem_union.mp hz with ha | hc
        · exact ⟨j.1 (h ha).1, (h ha).2⟩
        · exact ⟨(k hc).1, fun a => (k hc).2 (i.1 a)⟩
      · exact Finset.disjoint_left.mpr (fun _ m n => (k n).2 (h m).1)
    · rintro ⟨rfl, i, _, h, A, C, x, g, d, rfl, p, q⟩
      obtain ⟨E, j, k, l, m⟩ := i.split (fun _ z => h (Finset.mem_union_left _ z))
        (fun _ z => h (Finset.mem_union_right _ z)) d
      exact ⟨a, b, (x, E, g), ⟨rfl, j, A, l, p⟩, ⟨rfl, k, C, m, q⟩, rfl⟩
  · simp [seq, Ans.bind, run]

theorem pure_out {x y : X} {s t : State 𝔸} {b} :
    (pureC x s).out b (y, t) ↔ b = false ∧ s.1.Grows t.1 ∧ y = x ∧ t.2 = s.2 := by
  simp [pureC, run, keep]

@[simp] theorem seq_assoc {Z : Type} (f : Cmd 𝔸 X) (g : X → Cmd 𝔸 Y) (k : Y → Cmd 𝔸 Z) :
    seq (seq f g) k = seq f (fun x => seq (g x) k) := funext fun _ => assoc ..

@[simp] theorem pure_run (x : X) (b : Bool) (r : X → Step 𝔸 Y) :
    seq (pureC x) (fun a => run b (r a)) = run b (r x) := by
  unfold pureC
  rw [chain_run, Bool.false_or]
  congr 1
  ext
  simp [chain, keep]

@[simp] theorem run_pure (b : Bool) (r : Step 𝔸 X) : seq (run b r) pureC = run b r := by
  unfold pureC
  rw [chain_run, Bool.or_false]
  congr 1
  ext
  simp [chain, keep]

def signal : Cmd 𝔸 X := fun _ => ⟨fun _ _ => False, True⟩

@[simp] theorem signal_seq (k : X → Cmd 𝔸 Y) : seq signal k = signal := by ext <;> simp [seq, signal, Ans.bind]

def wait (f : Cmd 𝔸 X) := seq (pureC ()) fun _ => f

theorem pure_seq (x : X) (k : X → Cmd 𝔸 Y) : seq (pureC x) k = wait (k x) := by
  ext <;> simp [seq, wait, Ans.bind, pureC, run, keep, Prod.exists, -Bool.exists_bool]

@[simp] theorem wait_run (b : Bool) (r : Step 𝔸 X) : wait (run b r) = run b r :=
  pure_run () b (fun _ => r)

theorem wait_seq (f : Cmd 𝔸 X) (g : X → Cmd 𝔸 Y) : wait (seq f g) = seq (wait f) g :=
  (seq_assoc ..).symm

@[simp] theorem wait_signal : wait (signal (𝔸 := 𝔸) (X := X)) = signal := by
  funext s
  ext
  · simp [wait, signal, seq, Ans.bind]
  · obtain ⟨E, h⟩ := s.1.next
    exact ⟨fun _ => trivial, fun _ => .inr ⟨false, ((), E, s.2), pure_out.mpr ⟨rfl, h, rfl, rfl⟩, trivial⟩⟩

end SSA.HeapTest.Refill
