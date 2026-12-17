module

public import Silmaril.Proofs.SSA.CASCounterTermination.Singleton
public import Silmaril.SSA.CASDiscard.Thms

/-! The tail after allocation has no private binders and a unique exit.
The universal step premise rules out infinite paths as well as finite deadlocks. -/

@[expose] public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] {p : Code A} {c : Config A}
    {V U W : RA.View A} {m n z : Mem A} {k : ℕ}

def Settles (c : Config A) (m : Mem A) : Prop :=
  ¬ RPoolDeadlocks9BA (Atomic.mach A) c m ∧ ¬ RPoolDiverges (Atomic.mach A) c m

theorem settles (hs : HasSupp p) (hb : ⊥ ≠ p)
    (ok : (∃ x, (St.init p).Done x) ∨ (St.init p).Enabled Thr.main)
    (cont : ∀ {B d n}, RPoolStep (Atomic.mach A) (solo p V) m B d n → Settles d n) :
    Settles (solo p V) m := by
  constructor
  · rintro ⟨_, _, reach, stuck⟩
    cases reach with
    | refl =>
      rcases stuck with ⟨nd, ne⟩ | ⟨_, _, _, _, _, empty⟩
      · exact ok.elim nd (ne Thr.main)
      · exact Atomic.not_blocked _ _ empty
    | step s r => exact (cont s).1 ⟨_, _, r, stuck⟩
  · rintro ⟨D, start, next⟩
    obtain ⟨_, here⟩ | ⟨_, _, _, s, more⟩ := next _ _ start
    · exact hb (actor hs here).2
    · exact (cont s).2 ⟨D, more, next⟩

variable {op : (Atomic.asig A).Kind} {a : (Atomic.asig A).Arg op}
    {κ : (Atomic.asig A).Ret op → Code A}

omit [Infinite A] in
theorem enabled (hs : HasSupp p) (eq : p = Tree.node ⟨.inl op, a⟩ κ) :
    (St.init p).Enabled Thr.main :=
  ⟨_, (St.tree_init_main hs).trans (congrArg some eq),
    (St.init p).enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩

theorem node_settles (hs : HasSupp p) (eq : p = Tree.node ⟨.inl op, a⟩ κ)
    (cont : ∀ {B d n}, RPoolStep (Atomic.mach A) (solo p V) m B d n → Settles d n) :
    Settles (solo p V) m :=
  settles hs (fun e => Tree.bot_ne_node _ _ (e.trans eq)) (.inr (enabled hs eq)) cont

structure Tail (k : ℕ) (c : Config A) (m : Mem A) (U : RA.View A) (n : Mem A) : Prop where
  total : Settles c m
  run : RPoolExitsN9BA (Atomic.mach A) k c m ∅ (.num 1) U n
  unique : ∀ {j B x W z}, RPoolExitsN9BA (Atomic.mach A) j c m B x W z →
    j = k ∧ B = ∅ ∧ x = .num 1 ∧ W = U ∧ z = n

theorem finish (hs : HasSupp p) (eq : p = Tree.ret (.num 1)) :
    Tail 0 (solo p V) m V m := by
  have done : (St.init p).Done (.num 1) := by
    refine St.done_iff.2 ⟨(St.tree_init_main hs).trans (congrArg some eq), ?_⟩
    exact fun _ _ here => .inl ⟨_, (actor hs here).2.trans eq⟩
  refine ⟨settles hs (fun e => Tree.bot_ne_ret _ (e.trans eq)) (.inl ⟨_, done⟩)
    (fun s => (ret_step hs eq s).elim), .done done, ?_⟩
  intro j B x W z run
  cases run with
  | done hx => exact ⟨rfl, rfl, hx.unique done, rfl, rfl⟩
  | step s _ => exact (ret_step hs eq s).elim

theorem prepend {l : A} {x y : Val A} {f : Val A ⊕ PUnit.{1} → Code A} {b : Val A ⊕ PUnit.{1}}
    (hs : HasSupp p) (hp : p = Tree.node ⟨.inl (.inr .cas), (l, x, y)⟩ f)
    (one : ∀ {r T g}, CASOutcomes.Step l x y V m r T g ↔ r = b ∧ T = W ∧ g = z)
    (next : HasSupp (f b) → Tail k (solo (f b) W) z U n) :
    Tail (k + 1) (solo p V) m U n := by
  have sf := hs
  rw [hp] at sf
  have tail := next (hasSupp_sub sf b)
  have step : RPoolStep (Atomic.mach A) (solo p V) m ∅ (solo (f b) W) z :=
    (node_step hs hp).2 ⟨b, W, one.2 ⟨rfl, rfl, rfl⟩, by simp, by simp, rfl⟩
  have only {B d g} (s : RPoolStep (Atomic.mach A) (solo p V) m B d g) :
      B = ∅ ∧ d = solo (f b) W ∧ g = z := by
    obtain ⟨_, _, act, _, _, rfl⟩ := (node_step hs hp).1 s
    obtain ⟨e, cmp⟩ := CASDiscard.binder_empty act
    obtain ⟨rfl, rfl, rfl⟩ := one.1 cmp
    exact ⟨e, rfl, rfl⟩
  refine ⟨node_settles hs hp ?_, ?_, ?_⟩
  · intro B d g s
    obtain ⟨_, rfl, rfl⟩ := only s
    exact tail.total
  · simpa only [Finset.empty_union] using RPoolExitsN9BA.step step tail.run
  · intro j B a T g run
    cases run with
    | done hx => exact (St.not_done_of_enabled (enabled hs hp) ⟨_, hx⟩).elim
    | step s rest =>
      obtain ⟨rfl, rfl, rfl⟩ := only s
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := tail.unique rest
      exact ⟨rfl, Finset.empty_union _, rfl, rfl, rfl⟩

end SSA.CASCounterTermination.Proofs
