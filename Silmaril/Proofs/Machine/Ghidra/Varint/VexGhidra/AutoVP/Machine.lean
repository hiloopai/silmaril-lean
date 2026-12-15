module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs

def put (f : Frame) (k : Code) (v : Nat) : Frame :=
  {f with unique := (8*k.length,v)::f.unique}

variable (l : Layout) (f : Frame) (k : Code) (w : Nat) (is : List Op)

@[simp] theorem write_slot (v : Nat) :
    f.write (slot k w) v = .ok (put f k v) := by rfl

@[simp] theorem read_slot (v : Nat) :
    (put f k v).read (slot k w) = .ok v := by
  simp [put, Frame.read, slot]

@[simp] theorem read_const (v : Nat) : f.read (constant w v) = .ok v := rfl

theorem walk_cons (i : Op) : walk l (i::is) f =
    (match step l i f with
    | .error e => .error e
    | .ok (.stop v) => .ok v
    | .ok (.advance n h) => walk l (is.drop n) h) := by
  rw [walk]
  cases step l i f with
  | error => rfl
  | ok a => cases a <;> rfl

@[simp] theorem trapped (e : Fault) : walk l (trap e) f = .error e := by
  unfold trap
  rw [walk_cons]
  rfl

@[simp] theorem slot_bits : (slot k w).bits = w := rfl

theorem unary (op : String) (a : Node) (v z : Nat)
    (ha : f.read a = .ok v) (hz : arithmetic op a.bits w v 0 = .ok z) :
    walk l (emit op (slot k w) [a] :: is) f = walk l is (put f k z) := by
  rw [walk_cons]
  simp [step, emit, ha, hz, bind, Except.bind, pure, Except.pure]

theorem two (op : String) (a b : Node) (v u z : Nat)
    (hn : op ≠ "LOAD") (ha : f.read a = .ok v) (hb : f.read b = .ok u)
    (hz : arithmetic op a.bits w v u = .ok z) :
    walk l (emit op (slot k w) [a,b] :: is) f = walk l is (put f k z) := by
  rw [walk_cons]
  simp [step, emit, hn, ha, hb, hz, bind, Except.bind, pure, Except.pure]

/-- A live operand is immutable and lies above the next free unique slot. -/
structure Live (f : Frame) (n : Nat) (a : Node) (v : Value) : Prop where
  width : a.bits = v.1
  value : f.read a = .ok v.2
  stable : a.space = "const" ∨ a.space = "unique" ∧ 8*n ≤ a.offset
  boolean : v.1 = 1 → v.2 < 2

def Keeps (f h : Frame) (n : Nat) : Prop :=
  ∀ a v, Live f (n+1) a v → Live h n a v

theorem keep (h : Frame) (n : Nat) (hu : h.unique = f.unique) : Keeps f h n := by
  intro a v ⟨w,r,s,b⟩
  rcases s with c | ⟨c,d⟩
  · exact ⟨w, by simpa [Frame.read,c] using r, .inl c,b⟩
  · exact ⟨w, by simpa [Frame.read,c,hu] using r, .inr ⟨c,by omega⟩,b⟩

theorem above (v : Nat) (a : Node) (y : Value) (h : Live f (k.length+1) a y) :
    Live (put f k v) (k.length+1) a y := by
  refine ⟨h.width, ?_, h.stable,h.boolean⟩
  rcases h.stable with c | ⟨c,d⟩
  · simpa [Frame.read,c] using h.value
  · have ne : 8*k.length ≠ a.offset := by omega
    have no : (a.offset == 8*k.length) = false := by simp [Ne.symm ne]
    simpa [Frame.read,c,put,List.lookup,no] using h.value

theorem born (v : Nat) (b : w = 1 → v < 2) :
    Live (put f k v) k.length (slot k w) (w,v) :=
  ⟨rfl,read_slot f k w v,.inr ⟨rfl,Nat.le_refl _⟩,b⟩

theorem guardShift (b : Node) (v : Nat) (hb : f.read b = .ok v) :
    walk l (effect "CALLOTHER" [constant 32 1,constant 8 w,b] :: is) f =
    if v < w then walk l is f else .error (.shiftOutOfRange w v) := by
  rw [walk_cons]
  by_cases h : v < w <;> simp [step,effect,constant,h,hb,bind,Except.bind,pure,Except.pure,throw,throwThe]
  rfl

def Accepts (l : Layout) (f : Frame) (k : Code) (tail : Nat → List Op)
    (R : Value → Except Fault Flow) : Prop :=
  ∀ w v h, h.guest = f.guest → h.caller = f.caller → Keeps f h k.length →
    Live h k.length (slot k w) (w,v) → walk l (tail w) h = R (w,v)

theorem finish {tail : Nat → List Op} {R : Value → Except Fault Flow} (H : Accepts l f k tail R) (v : Nat) (b : w = 1 → v < 2) :
    walk l (tail w) (put f k v) = R (w,v) :=
  H _ _ _ rfl rfl (fun a y h => keep _ _ _ rfl a y (above f k v a y h)) (born f k w v b)

def aluCode (k : Code) (tail : Nat → List Op) (name : String) (as : List Node) :=
  match evalOp name (as.map fun a => (a.bits,0)) with
  | .error e => trap e
  | .ok (w,_) => scalar name (slot k w) as ++ tail w
