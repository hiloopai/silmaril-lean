module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Operands

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs

abbrev StackRel (f : Frame) (n : Nat) := Zip (Zip (Live f n))
abbrev EnvRel (f : Frame) (n : Nat) :=
  Zip (fun (a : Nat × Node) (b : Nat × Value) => a.1 = b.1 ∧ Live f n a.2 b.2)

theorem carry {f h n as vs} (q : Keeps f h n) (s : StackRel f (n+1) as vs) :
    StackRel h n as vs := s.mono fun _ _ r => r.mono q

theorem retain {f h n as vs} (q : Keeps f h n) (s : EnvRel f (n+1) as vs) :
    EnvRel h n as vs := s.mono fun _ _ r => ⟨r.1,q _ _ r.2⟩

theorem lookup {f n as vs} (s : EnvRel f n as vs) (i : Nat) :
    match as.lookup i, vs.find? (·.1 == i) with
    | none,none => True
    | some a,some v => Live f n a v.2
    | _,_ => False := by
  induction s with
  | nil => trivial
  | @cons a b as bs h _ ih =>
    obtain ⟨j,x⟩ := a
    obtain ⟨d,y⟩ := b
    obtain ⟨rfl,r⟩ := h
    by_cases e : i = j
    · subst i; simpa using r
    · have no : (i == j) = false := by simp [e]
      simpa [List.lookup,no,Ne.symm e] using ih

theorem present {f n as vs} (s : EnvRel f n as vs) (i : Nat) :
    (as.lookup i).isSome = (vs.find? (·.1 == i)).isSome := by
  have h := lookup s i
  split at h <;> simp_all only [Option.isSome]

theorem erased {f n as vs} (s : EnvRel f n as vs) (i : Nat) :
    ((as.map fun p => (p.1,p.2.bits,0)).find? (·.1 == i)).isSome =
    (vs.find? (·.1 == i)).isSome := by
  induction s with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,List.find?_cons,h.1]; split <;> simp_all

theorem written (f : Frame) (k : Code) (v : Nat) : Keeps f (put f k v) k.length :=
  fun a y h => keep _ _ _ rfl a y (above f k v a y h)
