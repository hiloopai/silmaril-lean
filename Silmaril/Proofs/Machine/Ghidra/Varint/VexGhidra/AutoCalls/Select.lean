module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Effects

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode
variable (l : Codec.Layout) (ts ks : List Nat)

private theorem conditional {n : Nat} {f : Frame} {a c : Node} {p : AutoVP.Value}
    (h : Rep n f c p) :
    AutoVP.PCode.step l (effect "CBRANCH" [a,c]) f =
      .ok (if (if p.1 == 1 then p.2 == 1 else p.2 != 0) then jump f a else .advance 0 f) := by
  simp only [AutoVP.PCode.step,effect,h.read,bind,Except.bind,pure,Except.pure]
  have b := h.boolean
  by_cases e : p.1 = 1 <;> simp [BoolOK,e] at * <;> grind

theorem branchCase (k : Code) (ih : Works l ts ks k) (pc : Nat) :
    Works l ts ks (.inl (.cbranch pc)::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate,run,trap_walk]
  rw [AutoCalls.walk, conditional l a]
  rename_i node p
  generalize (if p.1 == 1 then p.2 == 1 else p.2 != 0) = flag
  cases flag <;> try rfl
  exact ih _ _ _ _ _ (ht.keep same) (StackRep.keep rest same)

private theorem copy (f : Frame) (k : Code) (w : Nat) (a : Node) (v : Nat)
    (ha : f.read a = .ok v) (rest : List Instruction) :
    AutoCalls.walk l ks (.inl (emit "COPY" (AutoCalls.slot k w) [a]) :: rest) f =
      AutoCalls.walk l ks rest (set f k v) := by
  rw [AutoCalls.walk]
  simp [AutoVP.PCode.step,emit,ha,bind,Except.bind,arithmetic]
  rfl

theorem selectCase (k : Code) (ih : Works l ts ks k) : Works l ts ks (.inl .select::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> try simp only [AutoCalls.allocate,run,trap_walk]
  rename_i no np
  rcases rest with _ | ⟨_ | ⟨b, _ | _⟩, rest⟩ <;> try simp only [AutoCalls.allocate,run,trap_walk]
  rename_i yes yp
  rcases rest with _ | ⟨_ | ⟨c, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate,run,trap_walk]
  rename_i cond cp
  simp only [a.bits,b.bits,bne_iff_ne,beq_iff_eq]
  by_cases eq : yp.1 = np.1
  · simp only [ite_eq_left eq,show (yp.1 ≠ np.1) = False by simp [eq],ite_false,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    rw [copy l ks _ _ _ _ _ b.read,AutoCalls.walk,conditional l (c.keep (set_keeps f k yp.2))]
    simp only [beq_iff_eq]
    generalize (if cp.1 = 1 then cp.2 == 1 else cp.2 != 0) = flag
    split
    · exact pushResult l ts ks ih ht rest (set_keeps f k yp.2) (set_rep f k _ _ b.boolean)
    · simp only [Except.mapError,bind,Except.bind,List.drop_zero]
      rw [copy l ks _ _ _ _ _ (a.keep (set_keeps f k yp.2)).read]
      let h := set f k yp.2
      have keep : Keeps (k.length+1) f (set h k np.2) :=
        fun i hi => (set_keeps h k np.2 i hi).trans (set_keeps f k yp.2 i hi)
      exact pushResult l ts ks ih ht rest keep (set_rep h k _ _ (eq.symm ▸ a.boolean))
  · simp [eq]; rfl

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
