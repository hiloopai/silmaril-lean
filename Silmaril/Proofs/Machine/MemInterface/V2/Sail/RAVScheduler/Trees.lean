module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open InfiniteScheduler
variable {X : Type}

theorem translate_read (a : Nat) (f : SSA.Val Nat → SchedulerRA.Tree X) :
    translate (SSA.Tree.node ⟨.inl (.inl .read), a⟩ f) =
      SSA.Tree.node (R := Later.R) ⟨.inl .read, a⟩ (fun r => translate (f r)) := by
  unfold translate
  erw [SSA.Tree.dagger_fix, body, SSA.Tree.elim_node, layer, SSA.Tree.bind_node]
  simp only [SSA.Tree.ret_bind, Sum.elim_inr]

theorem translate_write (a : Nat × SSA.Val Nat) (f : PUnit → SchedulerRA.Tree X) :
    translate (SSA.Tree.node ⟨.inl (.inl .write), a⟩ f) =
      SSA.Tree.node (R := Later.R) ⟨.inl .write, a⟩ (fun r => translate (f r)) := by
  unfold translate
  erw [SSA.Tree.dagger_fix, body, SSA.Tree.elim_node, layer, SSA.Tree.bind_node]
  simp only [SSA.Tree.ret_bind, Sum.elim_inr]

theorem translate_thread (k : SSA.ThrKind) (v : Sig.Arg (.inr k))
    (f : Sig.Ret (.inr k) → SchedulerRA.Tree X) :
    translate (SSA.Tree.node ⟨.inr k, v⟩ f) =
      SSA.Tree.node (R := Later.R) ⟨.inr k, v⟩ (fun r => translate (f r)) := by
  unfold translate
  erw [SSA.Tree.dagger_fix, body, SSA.Tree.elim_node, layer, SSA.Tree.bind_node]
  simp only [SSA.Tree.ret_bind, Sum.elim_inr]

theorem translate_ret (x : X) :
    translate (SSA.Tree.ret x) = SSA.Tree.ret x := by
  rw [translate, SSA.Tree.dagger_fix, body, SSA.Tree.elim_ret, SSA.Tree.ret_bind]; rfl

variable [SSA.Nom.Nominal Nat X]

private theorem perm_body (π : SSA.Nom.FinPerm Nat) (t : SchedulerRA.Tree X) :
    π • body t = body (π • t) := by
  rcases SSA.Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, f, rfl⟩
  · simp only [body, SSA.Tree.elim_bot, SSA.Tree.smul_bot]
  · simp only [body, SSA.Tree.smul_ret, SSA.Tree.elim_ret]; rfl
  · rw [SSA.Tree.smul_node]
    simp only [body, SSA.Tree.elim_node]
    rcases k with (k | k) | k
    · cases k <;> simp only [layer, SSA.Tree.smul_bot, SSA.Tree.smul_node, SSA.Tree.smul_ret] <;> rfl
    · exact SSA.Tree.smul_bot π
    · simp only [layer, SSA.Tree.smul_node, SSA.Tree.smul_ret]; rfl

theorem translate_perm (π : SSA.Nom.FinPerm Nat) (t : SchedulerRA.Tree X) :
    π • translate t = translate (π • t) := by
  exact SSA.Tree.smul_dagger π (perm_body π) t

theorem translate_supported {t : SchedulerRA.Tree X} (h : SSA.HasSupp t) :
    SSA.HasSupp (translate t) := by
  obtain ⟨D, hd⟩ := h
  exact ⟨D, fun π hp => by rw [translate_perm, hd π hp]⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
