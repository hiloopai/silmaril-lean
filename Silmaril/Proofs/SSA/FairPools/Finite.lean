module

public import Silmaril.SSA.FairPools.Defs

/-!
# Finite choices, faults and exits

New proofs using Neel Krishnaswami's turn adequacy in *ssa-v2*,
`lean/SSA/Thread/Pool.lean`.
-/

public section
universe u
namespace SSA.FairPools.Proofs
open Nom

variable {ι : Type*} [DecidableEq ι] {m : Mode} {xs : List (Finset ι × ι)}

private theorem eligible {q t d} (h : Permits m q t d xs) :
    ∀ b ∈ xs, b.2 ∈ b.1 := by
  induction xs generalizing q t d with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨s, i⟩ := b
    obtain ⟨hl, _, hu⟩ := h
    exact List.forall_mem_cons.2 ⟨hl.1, ih hu⟩

/-- Work backwards, assigning a deadline of t to the chosen thread and
leaving the later deadlines of all other threads in place. -/
private theorem plan (h : ∀ b ∈ xs, b.2 ∈ b.1) (q : Finset ι) (t : ℕ) :
    ∃ d, (∀ i, t ≤ d i) ∧ Permits m q t d xs := by
  induction xs generalizing q t with
  | nil => exact ⟨fun _ => t, fun _ => le_rfl, trivial⟩
  | cons b xs ih =>
    obtain ⟨s, i⟩ := b
    obtain ⟨hi, hx⟩ := List.forall_mem_cons.1 h
    obtain ⟨f, bound, run⟩ := ih hx (m.remember q s) (t+1)
    let d := fun j => if j = i then t else f j
    have lo (j : ι) : t ≤ d j := by
      unfold d
      have := bound j
      split <;> omega
    refine ⟨d, lo, ⟨hi, fun j _ => by simpa [d] using lo j⟩, fun j => f j - (t+1), ?_⟩
    have eq : update (m.remember q s) t d i (fun j => f j - (t+1)) = f := by
      funext j
      unfold update
      split
      · rename_i h
        exact ite_eq_right h.2
      · exact Nat.add_sub_of_le (bound j)
    rwa [eq]

theorem allowed : Allowed m xs ↔ ∀ b ∈ xs, b.2 ∈ b.1 :=
  ⟨fun ⟨_, h⟩ => eligible h, fun h => let ⟨d, _, hd⟩ := plan h ∅ 0; ⟨d, hd⟩⟩

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i : Thr A} {B : Finset A}
  {c d : St A S X × W} {l : List (Finset (Thr A) × Thr A)} {x : X}

theorem round_step (r : Round M c i B d) : M.PoolStep c.1 c.2 B d.1 d.2 := by
  obtain ⟨_, ht, he⟩ := St.mem_enabled.1 r.1
  obtain ⟨_, e, h⟩ := Machine.turn_exits ht he r.2.2
  rw [Sum.inr.inj e]
  exact h r.2.1

theorem step_round (h : M.PoolStep s w B t v) : ∃ i, Round M (s,w) i B (t,v) := by
  obtain ⟨i, he, ex⟩ := h.turn
  exact ⟨i, St.mem_enabled.2 he, h.disjoint_st, ex⟩

theorem history_ok (h : History M c l B d) : ∀ b ∈ l, b.2 ∈ b.1 := by
  induction h with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨h.1, ih⟩

theorem history_reaches (h : History M c l B d) : M.PoolReaches c.1 c.2 d.1 d.2 := by
  induction h with
  | nil => exact .refl _ _
  | cons h _ ih => exact .step (round_step h) ih

theorem reaches_history (h : M.PoolReaches s w t v) : ∃ l B, History M (s,w) l B (t,v) := by
  induction h with
  | refl => exact ⟨_, _, .nil _⟩
  | step h _ ih =>
    obtain ⟨i, r⟩ := step_round h
    obtain ⟨_, _, hx⟩ := ih
    exact ⟨_, _, .cons r hx⟩

private theorem history_exits (h : History M c l B d) (hx : d.1.Done x) :
    M.PoolExits c.1 c.2 B x d.2 := by
  induction h with
  | nil => exact .done hx
  | cons r _ ih => exact .step (round_step r) (ih hx)

theorem exits : Exits M m (s,w) B x v ↔ M.PoolExits s w B x v := by
  refine ⟨fun ⟨_, _, h, _, hd⟩ => history_exits h hd, fun h => ?_⟩
  induction h with
  | done hx => exact ⟨[], _, .nil _, allowed.2 (by simp), hx⟩
  | step h _ ih =>
    obtain ⟨_, r⟩ := step_round h
    obtain ⟨_, _, hist, _, hx⟩ := ih
    exact ⟨_, _, .cons r hist, allowed.2 (history_ok (.cons r hist)), hx⟩

theorem selects : Selects M m c t v i ↔ M.PoolReaches c.1 c.2 t v ∧ t.Enabled i := by
  constructor
  · rintro ⟨xs, B, hr, h⟩
    have hi := allowed.1 h (t.enabled, i) (by simp)
    exact ⟨history_reaches hr, St.mem_enabled.1 hi⟩
  · rintro ⟨hr, hi⟩
    obtain ⟨xs, B, h⟩ := reaches_history hr
    refine ⟨xs, B, h, allowed.2 ?_⟩
    intro b hb
    rcases List.mem_append.1 hb with hx | hx
    · exact history_ok h b hx
    · obtain rfl := List.mem_singleton.1 hx
      exact St.mem_enabled.2 hi

theorem faults : Faults M m (s,w) ↔ M.PoolFaults s w := by
  constructor
  · rintro ⟨t, v, i, h, hf⟩
    obtain ⟨hr, _, ht, he⟩ := selects.1 h
    exact ⟨t, v, hr, Machine.turn_faults ht he hf⟩
  · rintro ⟨t, v, hr, hf⟩
    obtain ⟨i, hi, h⟩ := hf.turn
    exact ⟨t, v, i, selects.2 ⟨hr, hi⟩, h⟩

end SSA.FairPools.Proofs
