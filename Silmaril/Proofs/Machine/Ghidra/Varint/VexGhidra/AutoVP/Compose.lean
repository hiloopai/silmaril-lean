module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Operands
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Machine

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs

theorem follow (l : Layout) (ops rest : List Op) (f : Frame) :
    match straight l ops f with
    | .error e => walk l (ops ++ rest) f = .error e
    | .ok (some h) => walk l (ops ++ rest) f = walk l rest h
    | .ok none => True := by
  induction ops generalizing f with
  | nil => rfl
  | cons i is ih =>
    simp only [straight,List.cons_append,walk_cons]
    cases step l i f with
    | error => rfl
    | ok a =>
      cases a with
      | stop => trivial
      | advance n h => cases n with
        | zero => exact ih h
        | succ => trivial

theorem preserved {f h : Frame} {k : Code} {v : Value}
    (p : ScalarOutput f h (8*k.length) v) : Keeps f h k.length := by
  intro a y ⟨w,r,s,b⟩
  rcases s with c | ⟨c,d⟩
  · exact ⟨w, by simpa [Frame.read,c] using r, .inl c,b⟩
  · have eq := p.other a.offset (by omega)
    exact ⟨w, by simpa [Frame.read,c,eq] using r, .inr ⟨c,by omega⟩,b⟩

theorem alu (l : Layout) (f : Frame) (k : Code) (tail : Nat → List Op)
    (R : Value → Except Fault Flow) (H : Accepts l f k tail R)
    (n : String) {as vs} (h : Zip (Live f (k.length+1)) as vs) :
    walk l (aluCode k tail n as) f = (evalOp n vs >>= R) := by
  have spec := Linear.alu l f (8*k.length) n
    (h.mono fun _ _ a => ⟨a.width,a.value,a.boolean⟩)
  let rest := match probe n as with
    | .error _ => []
    | .ok (w,_) => tail w
  have eq : aluCode k tail n as = scalarChunk (8*k.length) n as ++ rest := by
    unfold aluCode scalarChunk rest probe
    split <;> simp_all [slot,uniqueAt]
  rw [eq]
  have cont := follow l (scalarChunk (8*k.length) n as) rest f
  cases e : evalOp n vs with
  | error err =>
    simp only [e,ScalarSpec] at spec
    rw [spec] at cont
    exact cont
  | ok v =>
    simp only [e,ScalarSpec] at spec
    obtain ⟨z,u,pr,steps,out⟩ := spec
    rw [steps] at cont
    simp only [rest,pr] at cont ⊢
    exact cont.trans (H _ _ u out.guest out.caller (preserved out)
      ⟨rfl,out.result.value,.inr ⟨rfl,Nat.le_refl _⟩,out.result.boolean⟩)
