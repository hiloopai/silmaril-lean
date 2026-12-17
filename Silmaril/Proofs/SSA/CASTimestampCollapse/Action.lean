module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Ordinary

/-! Physical atomic steps across a repeated timestamp. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] {l a : A} {k : ℕ} {V W : RA.View A}
  {h j : Hist A} {x y : Val A}

private theorem next_saved (r : History l k a h j) (v : Saved l k V W) :
    Saved l k (Atomic.casVw a V h.last h.lastTs) (Atomic.casVw a W j.last j.lastTs) := by
  have zero : Saved l k RA.View.zero RA.View.zero := ⟨le_rfl, fun bad => (Nat.not_lt_zero _ bad).elim⟩
  have eq : j.lastTs + 1 = (h.lastTs + 1) + offset l a := by rw [r.last]; omega
  exact join_saved (join_saved v (latest r).2) (set_saved zero eq)

omit [DecidableEq A] in
private theorem free_next (h : Hist A) : h.msg (h.lastTs + 1) = none := by
  by_contra used
  exact Nat.not_succ_le_self _ (Hist.le_lastTs used)

private def Replay {R : Type} (l : A) (k : ℕ) (a : A)
    (F : RA.View A → Hist A → Set ((R × RA.View A) × Hist A)) : Prop :=
  ∀ {V W h j b Z j'}, Saved l k V W → k < W.ts l → History l k a h j → ((b, Z), j') ∈ F W j →
    ∃ U h', ((b, U), h') ∈ F V h ∧ Saved l k U Z ∧ History l k a h' j'

private theorem cas_replay : Replay l k a (Atomic.casUpd a x y) := by
  rintro V W h j b Z j' v past r ⟨t, e, read, choice⟩
  rcases choice with ⟨ne, out⟩ | ⟨matchVal, free, out⟩
  · obtain ⟨z, P⟩ := e
    obtain ⟨s, U, hr, q⟩ := reads r v past read
    cases out
    exact ⟨_, _, ⟨s, (z, U), hr, .inl ⟨ne, rfl⟩⟩, join_saved v q, r⟩
  · obtain ⟨rfl, rfl⟩ := r.chain.reads_eq_last read free
    cases out
    have q := next_saved r v
    exact ⟨_, _, ⟨_, _, h.reads_last _, .inr ⟨(latest r).1.trans matchVal, free_next h, rfl⟩⟩,
      q, extend r q y⟩

private theorem xchg_replay : Replay l k a (Atomic.xchgUpd a y) := by
  rintro V W h j b Z j' v _ r ⟨t, e, read, free, out⟩
  obtain ⟨rfl, rfl⟩ := r.chain.reads_eq_last read free
  cases out
  have q := next_saved r v
  refine ⟨_, _, ⟨_, _, h.reads_last _, free_next h, ?_⟩, q, extend r q y⟩
  have eq : h.last.1 = j.last.1 := (latest r).1
  rw [eq]

private theorem unshare_replay : Replay l k a (Atomic.unsUpd a) := by
  rintro V W h j b Z j' v past r ⟨t, e, u, hu, read, free, clock, last, out⟩
  obtain ⟨rfl, rfl⟩ := r.chain.reads_eq_last read free
  cases out
  have joined := join_saved v (latest r).2
  have high := past.trans_le (RA.View.le_sup_left W j.lastVw l)
  obtain ⟨s, hs, c, g, eq, after⟩ := reset r joined high clock last
  have q := set_saved joined eq
  refine ⟨_, _, ⟨_, _, s, hs, h.reads_last _, free_next h, c, g, ?_⟩, q,
    one q eq after hs hu j.lastVal⟩
  have val : h.last.1 = j.last.1 := (latest r).1
  rw [val]
  rfl

variable [Infinite A] {m n p : Mem A} {B : Finset A} {Z : RA.View A}

private theorem access_safe {R : Type} [Nominal A R] {F G : Hist A → Set (R × Hist A)}
    (v : Saved l k V W) (past : k < W.ts l) (r : Memory l k m n)
    (ok : Atomic.acc a V m F ≠ none) : Atomic.acc a W n G ≠ none := by
  obtain ⟨h, e, seen⟩ := Atomic.acc_ne_none ok
  obtain ⟨j, f, q⟩ := lookup r e
  rw [Atomic.acc_some f (first_seen q v past seen)]
  exact Option.some_ne_none _

private theorem access_step {R : Type} [Nominal A R] {b : R}
    {F : RA.View A → Hist A → Set ((R × RA.View A) × Hist A)} (replay : Replay l k a F)
    (v : Saved l k V W) (past : k < W.ts l) (r : Memory l k m n)
    (ok : Atomic.acc a V m (F V) ≠ none)
    (run : ∃ O, Atomic.acc a W n (F W) = some O ∧ Res.mk B ((b, Z), p) ∈ O ∧
      B ⊆ supp ((b, Z), p) ∧ Disjoint B (supp n)) :
    ∃ U q, (∃ O, Atomic.acc a V m (F V) = some O ∧ Res.mk B ((b, U), q) ∈ O ∧
      B ⊆ supp ((b, U), q) ∧ Disjoint B (supp m)) ∧ Saved l k U Z ∧ Memory l k q p := by
  obtain ⟨h, e, seen⟩ := Atomic.acc_ne_none ok
  obtain ⟨j, f, q⟩ := lookup r e
  obtain ⟨_, step, mem, sub, _⟩ := run
  obtain ⟨_, rfl, _, upd, rfl⟩ := Atomic.acc_mem f step mem sub
  obtain ⟨U, _, low, hv, cell⟩ := replay v past q upd
  exact ⟨U, _, ⟨_, Atomic.acc_some e seen, ⟨_, _, low, rfl⟩, Finset.empty_subset _,
    Finset.disjoint_empty_left _⟩, hv, insert_mem r cell⟩

variable (op : (Atomic.asig A).Kind) (arg : (Atomic.asig A).Arg op)

theorem action_safe (v : Saved l k V W) (past : k < W.ts l) (r : Memory l k m n)
    (ok : (Atomic.mach A).step ⟨op, (arg, V)⟩ m ≠ none) :
    (Atomic.mach A).step ⟨op, (arg, W)⟩ n ≠ none := by
  cases op with
  | inl op => exact ordinary_safe op arg v past r ok
  | inr op =>
    cases op with
    | allocAt => exact ordinary_safe .alloc arg v past r ok
    | cas => obtain ⟨a, x, y⟩ := arg; exact access_safe v past r ok
    | xchg => obtain ⟨a, y⟩ := arg; exact access_safe v past r ok
    | unshare => exact access_safe v past r ok

theorem action_step {b : (Atomic.asig A).Ret op} (v : Saved l k V W) (past : k < W.ts l)
    (r : Memory l k m n) (ok : (Atomic.mach A).step ⟨op, (arg, V)⟩ m ≠ none)
    (run : (Atomic.mach A).ActStep ⟨op, (arg, W)⟩ n B (b, Z) p) :
    ∃ U q, (Atomic.mach A).ActStep ⟨op, (arg, V)⟩ m B (b, U) q ∧ Saved l k U Z ∧ Memory l k q p := by
  cases op with
  | inl op => exact ordinary_step op arg v past r ok run
  | inr op =>
    cases op with
    | allocAt => exact ordinary_step .alloc arg v past r ok run
    | cas =>
      obtain ⟨a, x, y⟩ := arg
      exact access_step (R := Val A ⊕ PUnit.{1}) cas_replay v past r ok run
    | xchg =>
      obtain ⟨a, y⟩ := arg
      exact access_step (R := Val A) xchg_replay v past r ok run
    | unshare => exact access_step (R := Val A) unshare_replay v past r ok run

end SSA.CASTimestampCollapse.Proofs
