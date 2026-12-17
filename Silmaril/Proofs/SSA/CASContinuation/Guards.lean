module

public import Silmaril.Proofs.SSA.CASContinuation.Actions

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {G : Finset A}
    {V W : RA.View A} {m n : Mem A}

private theorem acc_ok {R : Type} [Nominal A R] {a : A} {u u' : Hist A → Set (R × Hist A)}
    (e : MemEq G m n) (p : ViewEq G V W) (ok : Atomic.acc a V m u ≠ none) :
    Atomic.acc a W n u' ≠ none := by
  obtain ⟨h, loc, seen⟩ := Atomic.acc_ne_none ok
  obtain ⟨j, loc', ha, q⟩ := e.get loc
  rw [q.first, p _ ha] at seen
  exact (Atomic.acc_some loc' seen).trans_ne (Option.some_ne_none _)

private theorem atomic_ok (e : MemEq G m n) (p : ViewEq G V W)
    {k : (Atomic.asig A).Kind} {v : (Atomic.asig A).Arg k}
    (ok : (Atomic.mach A).step ⟨k, (v, V)⟩ m ≠ none) :
    (Atomic.mach A).step ⟨k, (v, W)⟩ n ≠ none := by
  rcases k with k | (_ | _ | _ | _)
  · cases k with
    | alloc => exact (RAV.step_alloc v W n).trans_ne (Option.some_ne_none _)
    | flip => exact (RAV.step_flip v W n).trans_ne (Option.some_ne_none _)
    | read =>
      obtain ⟨h, loc, seen⟩ := RAV.read_ne_none ok
      obtain ⟨_, loc', ha, q⟩ := e.get loc
      rw [q.last, p _ ha] at seen
      exact (RAV.step_read loc' seen).trans_ne (Option.some_ne_none _)
    | write =>
      obtain ⟨a, w⟩ := v
      obtain ⟨h, loc, seen⟩ := RAV.write_ne_none ok
      obtain ⟨_, loc', ha, q⟩ := e.get loc
      rw [q.first, p _ ha] at seen
      exact (RAV.step_write loc' seen).trans_ne (Option.some_ne_none _)
    | free =>
      obtain ⟨h, loc, seen⟩ := RAV.free_ne_none ok
      obtain ⟨_, loc', ha, q⟩ := e.get loc
      rw [q.first, p _ ha] at seen
      exact (RAV.step_free loc' seen).trans_ne (Option.some_ne_none _)
  · exact (RAV.step_alloc v W n).trans_ne (Option.some_ne_none _)
  · exact acc_ok e p ok
  · exact acc_ok e p ok
  · exact acc_ok e p ok

theorem fault_action (e : MemEq G m n) (p : ViewEq G V W)
    {k : (SigW A).Kind} {v : (SigW A).Arg k}
    (f : (machine A).step ⟨k, (v, V)⟩ m = none) :
    (machine A).step ⟨k, (v, W)⟩ n = none := by
  rcases k with k | γ
  · by_contra ok
    exact atomic_ok e.symm p.symm ok f
  · have eq : Atomic.eraseW (Atomic.Counting.IFam A) m = Atomic.eraseW _ n :=
      Prod.ext e.erased rfl
    let M := (Atomic.heapW A (Atomic.Counting.IFam A)).withGhostTD16 (Ref.TyDen (Std.base A))
    change (M.step ⟨.inr γ, v⟩ (Atomic.eraseW _ m)).map (ghostOut V m) = none at f
    change (M.step ⟨.inr γ, v⟩ (Atomic.eraseW _ n)).map (ghostOut W n) = none
    rw [Option.map_eq_none_iff] at f ⊢
    rw [eq] at f
    exact f

theorem blocked_action (e : MemEq G m n) {k : (SigW A).Kind} {v : (SigW A).Arg k}
    (s : (machine A).step ⟨k, (v, V)⟩ m = some ∅) :
    (machine A).step ⟨k, (v, W)⟩ n = some ∅ := by
  rcases k with k | γ
  · exact (Atomic.not_blocked ⟨k, (v, V)⟩ m s).elim
  · have eq : Atomic.eraseW (Atomic.Counting.IFam A) m = Atomic.eraseW _ n :=
      Prod.ext e.erased rfl
    let M := (Atomic.heapW A (Atomic.Counting.IFam A)).withGhostTD16 (Ref.TyDen (Std.base A))
    change (M.step ⟨.inr γ, v⟩ (Atomic.eraseW _ m)).map (ghostOut V m) = some ∅ at s
    change (M.step ⟨.inr γ, v⟩ (Atomic.eraseW _ n)).map (ghostOut W n) = some ∅
    rw [Option.map_eq_some_iff] at s ⊢
    obtain ⟨O, hs, empty⟩ := s
    have hs' := hs
    rw [eq] at hs'
    refine ⟨O, hs', Set.eq_empty_iff_forall_notMem.mpr fun o ho => ?_⟩
    obtain ⟨b, hb, _⟩ := (mem_ghostOut_erase_iff Atomic.stW_w1 _ _ W hs').mp ho
    rw [← eq] at hb
    have hit := (mem_ghostOut_erase_iff Atomic.stW_w1 _ _ V hs).mpr ⟨b, hb, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.mp empty _ hit

end SSA.CASContinuation.Proofs
