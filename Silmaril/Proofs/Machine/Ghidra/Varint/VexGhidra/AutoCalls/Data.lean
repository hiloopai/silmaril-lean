module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Base

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode
variable (l : Codec.Layout) (ts ks : List Nat)

theorem rspCase (k : Code) (ih : Works l ts ks k) : Works l ts ks (.inr .rsp :: k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate, run, trap_walk]
  rw [AutoCalls.walk, a.read]
  exact ih _ _ _ _ _ (ht.keep (fun _ _ => rfl)) (StackRep.keep rest (fun _ _ => rfl))

theorem loadWordCase (k : Code) (ih : Works l ts ks k) : Works l ts ks (.inr .loadWord::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate, run, trap_walk]
  rw [AutoCalls.walk, a.read]
  simp only [Except.mapError, bind, Except.bind]
  split <;> try rfl
  rename_i v _
  let h := { f with caller := v.2 }
  have keeps : Keeps (k.length+1) f (set h k v.1) := set_keeps h k v.1
  exact ih _ _ _ _ _ (ht.keep keeps)
    (.cons (.cons (set_rep h k 64 v.1 (by simp [BoolOK])) .nil) (StackRep.keep rest keeps))

theorem widthCase (k : Code) (ih : Works l ts ks k) (w : Nat) :
    Works l ts ks (.inl (.width w)::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate, run, trap_walk]
  rw [a.bits]
  split
  · exact ih _ _ _ _ _ (ht.keep same) (.cons (.cons (a.keep same) .nil) (StackRep.keep rest same))
  · rw [trap_walk]; rfl

theorem consCase (k : Code) (ih : Works l ts ks k) : Works l ts ks (.inl .cons::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨a, _ | ⟨_ | ⟨b, _ | _⟩, rest⟩⟩ <;>
    simp only [AutoCalls.allocate, run, trap_walk]
  exact ih _ _ _ _ _ (ht.keep same) (StackRep.keep (.cons (.cons b a) rest) same)

theorem saveCase (k : Code) (ih : Works l ts ks k) (i : Nat) :
    Works l ts ks (.inl (.save i)::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> try simp only [AutoCalls.allocate, run, trap_walk]
  rcases rest with _ | ⟨_ | ⟨b, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate, run, trap_walk]
  simp only [a.bits,b.bits,bne_iff_ne,beq_iff_eq]
  split
  · rw [trap_walk]; rfl
  · rw [ite_eq_left (by grind)]
    exact ih _ _ _ _ _ ((ht.keep same).save (a.keep same) i) (StackRep.keep rest same)

theorem fetchCase (k : Code) (ih : Works l ts ks k) (i : Nat) :
    Works l ts ks (.inl (.fetch i)::k) := by
  intro f t e x vs ht hv
  have hi := ht i
  simp only [AutoCalls.allocate,run,lookupTemp]
  cases ha : t.lookup i <;> cases hb : e.find? (·.1 == i) <;>
    simp only [ha,hb] at hi
  · rw [trap_walk]; rfl
  · exact ih _ _ _ _ _ (ht.keep same) (.cons (.cons (hi.keep same) .nil) (hv.keep same))

theorem declareCase (k : Code) (ih : Works l ts ks k) (i : Nat) :
    Works l ts ks (.inl (.declare i)::k) := by
  intro f t e x vs ht hv
  simp only [AutoCalls.allocate,run,ht.present]
  cases ts[i]? <;> simp
  · rfl
  rename_i w
  cases validWidth w <;> simp <;> try rfl
  split <;> try {rw [trap_walk]; rfl}
  exact ih _ _ _ _ _ (ht.keep same)
    (.cons (.cons (literalRep _ _ w 0 (by simp [BoolOK])) .nil) (hv.keep same))

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
