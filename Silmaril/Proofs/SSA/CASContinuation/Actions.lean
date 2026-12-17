module

public import Silmaril.Proofs.SSA.CASContinuation.Memory

/-! Matching the actual machine's replies. In particular, CAS need
not read the last entry. Preserve the read timestamp and the gap test. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {G B : Finset A}
    {V W U : RA.View A} {m n m' : Mem A}

private theorem plain (e : MemEq G m n) (p : ViewEq G V W)
    (fr : Disjoint B G) (fn : Disjoint B (supp n)) (fw : Disjoint B (supp W))
    {k : Std.SEOpD16} {v : (Std.asigD16 A).Arg k} {b : (Std.asigD16 A).Ret k}
    (act : (mach A).ActStep ⟨k, (v, V)⟩ m B (b, U) m') :
    ∃ T n', (mach A).ActStep ⟨k, (v, W)⟩ n B (b, T) n' ∧ ViewEq G U T ∧ MemEq G m' n' := by
  obtain ⟨_, hs, mem, sub, _⟩ := act
  have ok := hs.trans_ne (Option.some_ne_none _)
  cases k with
  | alloc =>
    obtain ⟨rfl, _, fv, _, t, ht, rfl, rfl⟩ := RAV.alloc_mem hs mem sub
    change A at b
    refine ⟨_, _, ?_, p.set b t, e.wr (Finset.disjoint_singleton_left.mp fr) v ht p⟩
    refine ⟨_, RAV.step_alloc v W n, ⟨b, t, ht, Finset.disjoint_singleton_left.mp fn, fv,
      Finset.disjoint_singleton_left.mp fw, rfl⟩, ?_, fn⟩
    change {b} ⊆ supp (𝔸 := A) ((b, W.set b t), wr n b t ht v W)
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  | flip =>
    obtain ⟨rfl, rfl, rfl⟩ := flip_mem hs mem sub
    refine ⟨_, _, ⟨_, step_flip v W n, ?_, Finset.empty_subset _, fn⟩, p, e⟩
    cases b with
    | inl _ => exact .inl rfl
    | inr _ => exact .inr rfl
  | read =>
    obtain ⟨h, loc, _⟩ := RAV.read_ne_none ok
    obtain ⟨j, loc', ha, q⟩ := e.get loc
    obtain ⟨seen, rfl, rfl, rfl, rfl⟩ := RAV.read_mem loc hs mem sub
    rw [q.last, p _ ha] at seen
    refine ⟨_, _, ⟨_, RAV.step_read loc' seen, ?_, Finset.empty_subset _, fn⟩, p.sup q.latest.2, e⟩
    rw [q.latest.1]
    exact Set.mem_singleton _
  | write =>
    obtain ⟨a, w⟩ := v
    obtain ⟨h, loc, _⟩ := RAV.write_ne_none ok
    obtain ⟨j, loc', ha, q⟩ := e.get loc
    obtain ⟨seen, rfl, t, ht, hv, hh, rfl, rfl⟩ := RAV.write_mem loc hs mem sub
    rw [q.first, p _ ha] at seen
    rw [p _ ha] at hv
    rw [q.last] at hh
    exact ⟨_, _, ⟨_, RAV.step_write loc' seen, ⟨t, ht, hv, hh, rfl⟩, Finset.empty_subset _, fn⟩,
      p.set a t, e.wr ha w ht p⟩
  | free =>
    obtain ⟨h, loc, _⟩ := RAV.free_ne_none ok
    obtain ⟨j, loc', ha, q⟩ := e.get loc
    obtain ⟨seen, rfl, rfl, rfl⟩ := RAV.free_mem loc hs mem sub
    rw [q.first, p _ ha] at seen
    exact ⟨_, _, ⟨_, RAV.step_free loc' seen, Set.mem_singleton _, Finset.empty_subset _, fn⟩,
      p, e.free v⟩

open Atomic (casVw)

private theorem atomic (e : MemEq G m n) (p : ViewEq G V W)
    (fr : Disjoint B G) (fn : Disjoint B (supp n)) (fw : Disjoint B (supp W))
    {k : (Atomic.asig A).Kind} {v : (Atomic.asig A).Arg k} {b : (Atomic.asig A).Ret k}
    (act : (Atomic.mach A).ActStep ⟨k, (v, V)⟩ m B (b, U) m') :
    ∃ T n', (Atomic.mach A).ActStep ⟨k, (v, W)⟩ n B (b, T) n' ∧
      ViewEq G U T ∧ MemEq G m' n' := by
  rcases k with k | (_ | _ | _ | _)
  · exact plain e p fr fn fw act
  · exact plain (k := .alloc) e p fr fn fw act
  · obtain ⟨a, old, new⟩ := v
    obtain ⟨_, hs, mem, sub, _⟩ := act
    obtain ⟨h, loc, _⟩ := Atomic.cas_ne_none (hs.trans_ne (Option.some_ne_none _))
    obtain ⟨j, loc', ha, q⟩ := e.get loc
    obtain ⟨seen, rfl, t, x, r, branch⟩ := Atomic.cas_mem loc hs mem sub
    obtain ⟨y, read, val, pub⟩ := q.reads r
    rw [q.first, p _ ha] at seen
    rw [p _ ha] at read
    have out := Atomic.acc_some (U := Atomic.casUpd a old new W) loc' seen
    rcases branch with ⟨ne, rfl, rfl, rfl⟩ | ⟨eq, gap, rfl, rfl, rfl⟩
    · refine ⟨_, _, ⟨_, out, ?_, Finset.empty_subset _, fn⟩, p.sup pub, e⟩
      rw [val] at ne ⊢
      exact ⟨_, j, ⟨t, y, read, .inl ⟨ne, rfl⟩⟩, by rw [FMap.insert_eq_self loc']; rfl⟩
    · have join : ViewEq G (casVw a V x t) (casVw a W y t) := (p.sup pub).sup (ViewEq.refl _)
      refine ⟨_, _, ⟨_, out, ?_, Finset.empty_subset _, fn⟩, join, e.insert ha (q.add new _ join)⟩
      exact ⟨_, _, ⟨t, y, read, .inr ⟨val.symm.trans eq, (q.absent _).mp gap, rfl⟩⟩, rfl⟩
  · obtain ⟨a, new⟩ := v
    obtain ⟨_, hs, mem, sub, _⟩ := act
    obtain ⟨h, loc, _⟩ := Atomic.xchg_ne_none (hs.trans_ne (Option.some_ne_none _))
    obtain ⟨j, loc', ha, q⟩ := e.get loc
    obtain ⟨seen, rfl, t, x, r, gap, rfl, rfl, rfl⟩ := Atomic.xchg_mem loc hs mem sub
    obtain ⟨y, read, val, pub⟩ := q.reads r
    rw [q.first, p _ ha] at seen
    rw [p _ ha] at read
    have join : ViewEq G (casVw a V x t) (casVw a W y t) := (p.sup pub).sup (ViewEq.refl _)
    refine ⟨_, _, ⟨_, Atomic.acc_some (U := Atomic.xchgUpd a new W) loc' seen, ?_,
      Finset.empty_subset _, fn⟩, join, e.insert ha (q.add new _ join)⟩
    rw [val]
    exact ⟨_, _, ⟨t, y, read, (q.absent _).mp gap, rfl⟩, rfl⟩
  · obtain ⟨_, hs, mem, sub, _⟩ := act
    change A at v
    obtain ⟨h, loc, _⟩ := Atomic.unshare_ne_none (hs.trans_ne (Option.some_ne_none _))
    obtain ⟨j, loc', ha, q⟩ := e.get loc
    obtain ⟨seen, rfl, t, x, s, ht, r, gap, hv, hh, rfl, rfl, rfl⟩ :=
      Atomic.unshare_mem loc hs mem sub
    obtain ⟨y, read, val, pub⟩ := q.reads r
    rw [q.first, p _ ha] at seen
    rw [p _ ha] at read
    rw [(p.sup pub) _ ha] at hv
    rw [q.last] at hh
    refine ⟨_, _, ⟨_, Atomic.acc_some (U := Atomic.unsUpd v W) loc' seen, ?_,
      Finset.empty_subset _, fn⟩, (p.sup pub).set v s, e.wr ha x.1 ht (p.sup pub)⟩
    rw [val]
    exact ⟨_, _, ⟨t, y, s, ht, read, (q.absent _).mp gap, hv, hh, rfl⟩, rfl⟩

abbrev SigW (A : Type) [DecidableEq A] [Infinite A] := Atomic.gsigW A (Atomic.Counting.IFam A)

theorem action (e : MemEq G m n) (p : ViewEq G V W)
    (fr : Disjoint B G) (fn : Disjoint B (supp n)) (fw : Disjoint B (supp W))
    {k : (SigW A).Kind} {v : (SigW A).Arg k} {b : (SigW A).Ret k}
    (act : (machine A).ActStep ⟨k, (v, V)⟩ m B (b, U) m') :
    ∃ T n', (machine A).ActStep ⟨k, (v, W)⟩ n B (b, T) n' ∧ ViewEq G U T ∧ MemEq G m' n' := by
  rcases k with k | γ
  · exact atomic e p fr fn fw act
  · have eraseEq : Atomic.eraseW (Atomic.Counting.IFam A) m = Atomic.eraseW _ n :=
      Prod.ext e.erased rfl
    obtain ⟨rfl, rfl, rfl, r⟩ := (ghostMach_actStep_ghost Atomic.stW_w1 _ _ _).mp act
    rw [eraseEq] at r
    exact ⟨_, _, (ghostMach_actStep_ghost Atomic.stW_w1 _ _ _).mpr ⟨rfl, rfl, rfl, r⟩, p, e⟩

end SSA.CASContinuation.Proofs
