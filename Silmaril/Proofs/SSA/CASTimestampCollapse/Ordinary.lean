module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Views

/-! Ordinary instructions during the comparison. A resetting write uses a
timestamp one smaller at the distinguished address and the same one elsewhere. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] {l a : A} {k t : ℕ} {V W Z : RA.View A}
  {m n p : Mem A} {h j : Hist A} {B : Finset A}

theorem first_seen (r : History l k a h j) (v : Saved l k V W) (past : k < W.ts l)
    (seen : h.firstTs ≤ V.ts a) : j.firstTs ≤ W.ts a :=
  r.first.trans ((Nat.add_le_add_right seen _).trans (advance v past a))

theorem reset (r : History l k a h j) (v : Saved l k V W) (past : k < W.ts l)
    (clock : W.ts a < t) (last : j.lastTs < t) :
    ∃ s, 0 < s ∧ V.ts a < s ∧ h.lastTs < s ∧ t = s + offset l a ∧ (a = l → k < t) := by
  have hv := advance v past a
  have hj := r.last
  refine ⟨t - offset l a, by omega, by omega, by omega, by omega, fun e => (r.past e).trans last⟩

variable [Infinite A]
variable (op : (Std.asigD16 A).Kind) (arg : (Std.asigD16 A).Arg op)

theorem ordinary_safe (v : Saved l k V W) (past : k < W.ts l) (r : Memory l k m n)
    (ok : (mach A).step ⟨op, (arg, V)⟩ m ≠ none) :
    (mach A).step ⟨op, (arg, W)⟩ n ≠ none := by
  cases op with
  | read =>
    obtain ⟨h, e, seen⟩ := RAV.read_ne_none ok
    obtain ⟨j, f, q⟩ := lookup r e
    have last := q.last.le.trans ((Nat.add_le_add_right seen _).trans (advance v past arg))
    rw [RAV.step_read f last]; exact Option.some_ne_none _
  | write =>
    obtain ⟨a, x⟩ := arg
    obtain ⟨h, e, seen⟩ := RAV.write_ne_none ok
    obtain ⟨j, f, q⟩ := lookup r e
    rw [RAV.step_write f (first_seen q v past seen)]; exact Option.some_ne_none _
  | free =>
    obtain ⟨h, e, seen⟩ := RAV.free_ne_none ok
    obtain ⟨j, f, q⟩ := lookup r e
    rw [RAV.step_free f (first_seen q v past seen)]; exact Option.some_ne_none _
  | alloc => exact (RAV.step_alloc arg W n).trans_ne (Option.some_ne_none _)
  | flip => exact (RAV.step_flip arg W n).trans_ne (Option.some_ne_none _)

theorem ordinary_step {b : (Std.asigD16 A).Ret op} (v : Saved l k V W) (past : k < W.ts l)
    (r : Memory l k m n) (ok : (mach A).step ⟨op, (arg, V)⟩ m ≠ none)
    (run : (mach A).ActStep ⟨op, (arg, W)⟩ n B (b, Z) p) :
    ∃ U q, (mach A).ActStep ⟨op, (arg, V)⟩ m B (b, U) q ∧ Saved l k U Z ∧ Memory l k q p := by
  obtain ⟨_, step, mem, sub, _⟩ := run
  cases op with
  | read =>
    obtain ⟨h, e, seen⟩ := RAV.read_ne_none ok
    obtain ⟨j, f, q⟩ := lookup r e
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := RAV.read_mem f step mem sub
    refine ⟨_, m, ⟨_, RAV.step_read e seen, ?_, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, join_saved v (latest q).2, r⟩
    rw [(latest q).1]
    exact Set.mem_singleton _
  | write =>
    obtain ⟨a, x⟩ := arg
    obtain ⟨h, e, seen⟩ := RAV.write_ne_none ok
    obtain ⟨j, f, q⟩ := lookup r e
    obtain ⟨_, rfl, t, ht, clock, last, rfl, rfl⟩ := RAV.write_mem f step mem sub
    obtain ⟨s, hs, c, g, eq, high⟩ := reset q v past clock last
    have hv := set_saved v eq
    exact ⟨_, _, ⟨_, RAV.step_write e seen, ⟨s, hs, c, g, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, hv, insert_mem r (one hv eq high hs ht x)⟩
  | free =>
    obtain ⟨h, e, seen⟩ := RAV.free_ne_none ok
    obtain ⟨j, f, _⟩ := lookup r e
    obtain ⟨_, rfl, rfl, rfl⟩ := RAV.free_mem f step mem sub
    exact ⟨_, _, ⟨_, RAV.step_free e seen, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, v, erase_mem r arg⟩
  | flip =>
    obtain ⟨rfl, rfl, rfl⟩ := RAV.flip_mem step mem sub
    refine ⟨_, _, ⟨_, RAV.step_flip .., ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩, v, r⟩
    cases b with
    | inl _ => exact .inl rfl
    | inr _ => exact .inr rfl
  | alloc =>
    change A at b
    obtain ⟨rfl, fm, fx, fw, t, ht, rfl, rfl⟩ := RAV.alloc_mem step mem sub
    have ne : b ≠ l := fun eq => fw (eq.symm ▸ RA.View.mem_supp.mpr (Nat.ne_zero_of_lt past))
    have fresh : b ∉ supp m := fun ha => fm (memory_supp r ha)
    have eq : t = t + offset l b := by simp [offset, ne]
    have hv := set_saved v eq
    refine ⟨V.set b t, wr m b t ht arg V, ⟨_, RAV.step_alloc ..,
      ⟨b, t, ht, fresh, fx, fun he => fw (RA.View.supp_subset_of_le v.le he), rfl⟩,
      ?_, Finset.disjoint_singleton_left.mpr fresh⟩, hv,
      insert_mem r (one hv eq (fun e => (ne e).elim) ht ht arg)⟩
    change {b} ⊆ supp (𝔸 := A) ((b, V.set b t), wr m b t ht arg V)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left

end SSA.CASTimestampCollapse.Proofs
