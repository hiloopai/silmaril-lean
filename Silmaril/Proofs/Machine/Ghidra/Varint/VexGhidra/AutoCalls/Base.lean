module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Literals

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode
variable (l : Codec.Layout) (ts ks : List Nat)

def Works (k : Code) :=
  ∀ (f : Frame) (t : Temps) (env : TempEnv) (x : List (List Node)) (vs : AutoVP.Stack),
    TempRep k.length f t env → StackRep k.length f x vs →
    AutoCalls.walk l ks (AutoCalls.allocate ts k t x) f =
      run l ts ks k f.guest env f.caller vs

@[simp] theorem trap_walk (e : Fault) (f : Frame) :
    AutoCalls.walk l ks (AutoCalls.trap e) f = .error (.vex e) := by
  unfold AutoCalls.trap AutoVP.PCode.trap
  simp only [List.map_cons,List.map_nil,AutoCalls.walk]
  rfl

theorem same {n : Nat} {f : Frame} : Keeps n f f := fun _ _ => rfl

theorem transferCase (k : Code) (h : Calls.Hint) : Works l ts ks (.inr (.transfer h)::k) := by
  intro f t e x vs ht hv
  cases hv with
  | nil => simp [AutoCalls.allocate,run]
  | cons av rest =>
    cases av with
    | nil => simp [AutoCalls.allocate,run]
    | cons a tail =>
      cases tail with
      | cons => simp [AutoCalls.allocate,run]
      | nil =>
        simp only [AutoCalls.allocate,run,a.bits]
        split <;> simp_all [AutoCalls.walk,a.read,a.bits,target] <;> rfl

theorem declareWordCase (k : Code) (ih : Works l ts ks k) (i : Nat) :
    Works l ts ks (.inr (.declareWord i)::k) := by
  intro f t e x vs ht hv
  simp only [AutoCalls.allocate,run,ht.present]
  cases ts[i]? <;> simp
  · rfl
  split <;> try {rw [trap_walk]; rfl}
  split <;> try {rw [trap_walk]; rfl}
  exact ih _ _ _ _ _ (ht.keep same)
    (.cons (.cons (literalRep _ _ 64 0 (by simp [BoolOK])) .nil) (hv.keep same))

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
