module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Flat

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode

inductive All₂ {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : All₂ r [] []
  | cons {a b as bs} : r a b → All₂ r as bs → All₂ r (a::as) (b::bs)

theorem All₂.mono {α β : Type} {r s : α → β → Prop} {xs ys}
    (h : All₂ r xs ys) (sub : ∀ {a b}, r a b → s a b) : All₂ s xs ys := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (sub a) ih

def BoolOK (w v : Nat) := w = 1 → v < 2

structure Rep (n : Nat) (f : Frame) (a : Node) (p : AutoVP.Value) : Prop where
  bits : a.bits = p.1
  read : f.read a = .ok p.2
  stable : a.space = "const" ∨ a.space = "unique" ∧ 8*n ≤ a.offset
  boolean : BoolOK p.1 p.2

abbrev StackRep (n : Nat) (f : Frame) := All₂ (All₂ (Rep n f))

def TempRep (n : Nat) (f : Frame) (t : Temps) (env : TempEnv) :=
  ∀ i, match t.lookup i, env.find? (·.1 == i) with
  | some a, some (_,p) => Rep n f a p
  | none, none => True
  | _,_ => False

/-- Writes below the live range, register updates and memory updates preserve live slots. -/
def Keeps (n : Nat) (f h : Frame) :=
  ∀ i, 8*n ≤ i → h.unique.lookup i = f.unique.lookup i

theorem Rep.keep {n : Nat} {f h : Frame} {a p} (r : Rep (n+1) f a p)
    (k : Keeps (n+1) f h) : Rep n h a p := by
  rcases r with ⟨w,v,sp,b⟩
  rcases sp with e | ⟨e,lo⟩
  · exact ⟨w,by simpa [Frame.read,e] using v,.inl e,b⟩
  · exact ⟨w,by simpa [Frame.read,e,k _ lo] using v,.inr ⟨e,by omega⟩,b⟩

theorem StackRep.keep {n : Nat} {f h : Frame} {x y} (r : StackRep (n+1) f x y)
    (k : Keeps (n+1) f h) : StackRep n h x y :=
  r.mono fun vs => vs.mono fun a => a.keep k

theorem TempRep.keep {n : Nat} {f h : Frame} {t env} (r : TempRep (n+1) f t env)
    (k : Keeps (n+1) f h) : TempRep n h t env := by
  intro i
  specialize r i
  split <;> simp_all
  exact r.keep k

theorem TempRep.save {n : Nat} {f : Frame} {t env a w v} (r : TempRep n f t env)
    (ra : Rep n f a (w,v)) (i : Nat) : TempRep n f ((i,a)::t) ((i,w,v)::env) := by
  intro j
  by_cases e : j = i
  · subst j; simpa [List.lookup_cons] using ra
  · simpa [List.lookup_cons, show (j == i) = false by simp [e], Ne.symm e] using r j

theorem TempRep.present {n : Nat} {f : Frame} {t env} (r : TempRep n f t env) (i : Nat) :
    (t.lookup i).isSome = (env.find? (·.1 == i)).isSome := by
  specialize r i
  cases ha : t.lookup i <;> cases hb : env.find? (·.1 == i) <;> simp_all

theorem literalRep (n : Nat) (f : Frame) (w v : Nat) (ok : BoolOK w v) :
    Rep n f (constant w v) (w,v) := ⟨rfl,rfl,.inl rfl,ok⟩

def set (f : Frame) (k : Code) (v : Nat) : Frame :=
  { f with unique := (8*k.length,v)::f.unique }

theorem set_keeps (f : Frame) (k : Code) (v : Nat) : Keeps (k.length+1) f (set f k v) := by
  intro i hi
  have ne : i ≠ 8*k.length := by omega
  simp [set,List.lookup_cons,show (i == 8*k.length) = false by simp [ne]]

theorem set_rep (f : Frame) (k : Code) (w v : Nat) (ok : BoolOK w v) :
    Rep k.length (set f k v) (AutoCalls.slot k w) (w,v) := by
  refine ⟨rfl,?_,.inr ⟨rfl,Nat.le_refl _⟩,ok⟩
  simp [Frame.read,AutoCalls.slot,set]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
