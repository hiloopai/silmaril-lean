module

public import Silmaril.Proofs.SSA.CASViewRefinement.Prefix

/-! The history and last-value observations of successful same-value CAS in
Neel Krishnaswami's physical machine. -/

public section
namespace SSA.CASViewRefinement.Proofs

open Nom RAV
variable {A : Type} {h : Hist A} {V W : RA.View A} {w : Val A}

private theorem add_same_last {t : ℕ} {f : Val A × RA.View A} (hr : h.msg t = some f)
    (free : h.msg (t + 1) = none) (matchVal : f.1 = w) :
    (h.add (t + 1) (Nat.succ_pos t) (w, W)).lastVal = h.lastVal := by
  have bound := Hist.le_lastTs (hr.trans_ne (Option.some_ne_none _))
  by_cases eq : t = h.lastTs
  · subst t
    rw [Hist.lastVal_add _ _ _ (Nat.lt_succ_self _), ← matchVal]
    exact congrArg Prod.fst (Option.some.inj (hr.symm.trans h.msg_lastTs))
  · have ne : h.lastTs ≠ t + 1 := fun e => h.msg_lastTs_ne (e.symm ▸ free)
    apply congrArg Prod.fst
    apply Hist.last_eq (T := h.lastTs)
    · rw [Hist.add_msg_ne _ _ _ ne, h.msg_lastTs]
    · intro s hs
      by_cases e : s = t + 1
      · omega
      · rw [Hist.add_msg_ne _ _ _ e] at hs
        exact Hist.le_lastTs hs

variable [DecidableEq A] [Infinite A] {l : A} {m n : Mem A}

/-- Success at equal expected and desired values preserves the erased heap but
adds a timestamp. Neither history lies below the other, even with gaps. -/
theorem same_value_success (hs : CASOutcomes.Step l w w V m (.inr .unit) W n) :
    erase n = erase m ∧ ¬ MLe m n ∧ ¬ MLe n m := by
  obtain ⟨O, he, ho, sub, _⟩ := hs
  obtain ⟨h, e, _⟩ := Atomic.cas_ne_none (he.trans_ne (Option.some_ne_none _))
  obtain ⟨_, _, t, f, hr, bad | ⟨hw, free, _, _, rfl⟩⟩ := Atomic.cas_mem e he ho sub
  · cases bad.2.1
  have changed : (h.add (t + 1) (Nat.succ_pos t) (w, W)).msg (t + 1) ≠ none := by
    rw [Hist.add_msg_self]
    exact Option.some_ne_none _
  refine ⟨?_, ?_, ?_⟩
  · rw [erase_insert, add_same_last hr.1 free hw, ← erase_insert, FMap.insert_eq_self e]
  · intro below
    have pair := below l
    rw [e, FMap.val_insert_self] at pair
    exact changed ((pair.1 _).mp free)
  · intro below
    have pair := below l
    rw [e, FMap.val_insert_self] at pair
    exact changed ((pair.1 _).mpr free)

variable {X : Type} [Nominal A X] {x z : X} {B : Finset A}

private theorem ret_no_node {i : Thr A} {a : (thrSig A (Atomic.asig A)).Act}
    {κ : (thrSig A (Atomic.asig A)).R a → Tree (thrSig A (Atomic.asig A)).R X}
    (ht : (St.init (Tree.ret x)).tree i = some (Tree.node a κ)) : False := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  exact Tree.ret_ne_node _ _ _ (Option.some.inj ((St.tree_init_main (Tree.finSupp_ret x)).symm.trans ht))

private theorem ret_safe : ¬ RPoolFaults (Atomic.mach A) (start (Tree.ret x) V) m := by
  rintro ⟨_, _, reach, fault⟩
  unfold start at reach
  cases reach with
  | refl => cases fault <;> exact ret_no_node ‹_›
  | step hs _ => cases hs <;> exact ret_no_node ‹_›

private theorem ret_mem (hx : RPoolExits (Atomic.mach A) (start (Tree.ret x) V) m B z n) :
    n = m := by
  unfold start at hx
  cases hx with
  | done _ => rfl
  | step hs _ => cases hs <;> exact (ret_no_node ‹_›).elim

private theorem immediate (x : X) (hs : CASOutcomes.Step l w w V m (.inr .unit) W n) :
    RPoolExitsV (Atomic.mach A) (start (discard l w w (Tree.ret x)) V) m ∅ x W n := by
  apply (discard_exits_iff (Tree.finSupp_ret x)).mpr
  exact ⟨_, _, _, hs, .done ⟨Option.some.inj (St.tree_init_main (Tree.finSupp_ret x)),
    fun _ _ e => by cases e⟩⟩

/-- Immediate return already tests the exact domain of the stronger refinement
that orders final histories. This is not a necessity claim for erased inclusion. -/
theorem ret_iff (x : X) :
    Refines (start (discard l w w (Tree.ret x)) V) m (start (Tree.ret x) V) m ↔
      ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l ∧ MismatchOnly h (V.ts l) w := by
  constructor
  · intro ref
    have ok : (Atomic.mach A).step ⟨.inr .cas, ((l, w, w), V)⟩ m ≠ none := fun bad =>
      ref.safe ⟨_, _, .refl .., .base (at_main (Tree.finSupp_ret x)) bad⟩
    obtain ⟨h, e, seen⟩ := Atomic.cas_ne_none ok
    refine ⟨h, e, seen, (mismatchOnly_iff (y := w) e seen).mpr ?_⟩
    rintro ⟨W, n, hs⟩
    obtain ⟨_, _, run, _, below⟩ := ref.exits (immediate x hs)
    rw [ret_mem run.exits] at below
    exact (same_value_success hs).2.1 below
  · rintro ⟨h, e, seen, only⟩
    exact discard_refines (Tree.finSupp_ret x) e seen only ret_safe

/-- In the unprojected scheduler outcome order, any successful same-value CAS
followed by immediate return gives a nominal exit absent from direct return. -/
theorem success_raw (x : X) (hs : CASOutcomes.Step l w w V m (.inr .unit) W n) :
    ¬ Pool.OutLe (outR (Atomic.mach A) (start (discard l w w (Tree.ret x)) V) m)
      (outR (Atomic.mach A) (start (Tree.ret x) V) m) := by
  obtain ⟨h, e, seen⟩ := Atomic.cas_ne_none (hs.choose_spec.1.trans_ne (Option.some_ne_none _))
  have ok := prefix_safe (w := w) (y := w) (Tree.finSupp_ret x) e seen (fun _ _ _ _ => ret_safe)
  unfold outR
  rw [ite_eq_right ok, ite_eq_right ret_safe]
  rintro ⟨_, _, eq, eq', sub⟩
  cases Option.some.inj eq
  cases Option.some.inj eq'
  rcases sub (.inl ⟨∅, x, n, (immediate x hs).exits, rfl⟩) with ⟨B, z, p, run, obs⟩ | ⟨_, bad⟩
  · have same := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty (Option.some.inj obs).symm).1
    have eq : m = n := (ret_mem run).symm.trans same
    exact (same_value_success hs).2.1 (eq ▸ MLe.refl m)
  · cases bad

end SSA.CASViewRefinement.Proofs
