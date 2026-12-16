module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Step
import Silmaril.SSA.CASWinners.Interval.Thms

/-! Bound every thread and every publication at the new location by
the input view away from that location. No invariant on the frame's
own publications is needed. -/

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {l : A} {V U : RA.View A} {vs : Views A} {m n : Mem A} {B : Finset A}
    {σ : St A (Atomic.asig A) X} {c : St A (Atomic.asig A) X × Views A}
    {z : Option (Val A)} {out : Val A → X} {x : X}

private def Bound (l : A) (V U : RA.View A) : Prop := ∀ a ≠ l, U.ts a ≤ V.ts a

omit [Infinite A] in
private theorem Bound.sup {W : RA.View A} (u : Bound l V U) (w : Bound l V W) : Bound l V (U ⊔ W) :=
  fun a ne => by rw [RA.View.sup_ts]; exact max_le (u a ne) (w a ne)

omit [Infinite A] in
private theorem Bound.set (u : Bound l V U) (t : ℕ) : Bound l V (U.set l t) :=
  fun a ne => by rw [RA.View.set_ts_ne U t ne]; exact u a ne

private def Threads (l : A) (V : RA.View A) (vs : Views A) := ∀ i, Bound l V (vs.view i)

omit [Infinite A] in
private theorem Threads.set (h : Threads l V vs) (i : Thr A) (u : Bound l V U) :
    Threads l V (vs.setView i U) := by
  intro j
  by_cases e : j = i
  · subst j; rwa [Views.view_setView_self]
  · rw [Views.view_setView_of_ne _ e]; exact h _

omit [Infinite A] in
private theorem Threads.drop (h : Threads l V vs) (a : A) : Threads l V (vs.dropThr a) := by
  intro j
  by_cases e : j = Sum.inl a
  · subst j
    simp only [Views.view_inl, Views.dropThr, Views.thr_mk, FMap.val_erase_self]
    exact fun _ _ => Nat.zero_le _
  · rw [Views.view_dropThr_of_ne _ e]; exact h _

private def Published (l : A) (V : RA.View A) (m : Mem A) :=
  ∀ h : Hist A, m.val l = some ⟨h⟩ → ∀ t e, h.msg t = some e → Bound l V e.2

omit [Infinite A] in
private theorem published_wr (hu : Bound l V U) (t : ℕ) (ht : 0 < t) (w : Val A) :
    Published l V (wr m l t ht w U) := by
  intro h e s msg loc
  simp only [wr, FMap.val_insert_self, Option.some.injEq, Excl.mk.injEq] at e
  rw [← e, Hist.one_msg] at loc
  split at loc
  · cases Option.some.inj loc; exact hu.set t
  · cases loc

omit [Infinite A] in
private theorem Published.add (hm : Published l V m) {h : Hist A} (e : m.val l = some ⟨h⟩)
    (hu : Bound l V U) (t : ℕ) (ht : 0 < t) (w : Val A) :
    Published l V (m.insert l ⟨h.add t ht (w, U)⟩) := by
  intro H loc s msg here
  simp only [FMap.val_insert_self, Option.some.injEq, Excl.mk.injEq] at loc
  rw [← loc, Hist.add_msg] at here
  split at here
  · cases Option.some.inj here; exact hu
  · exact hm _ e _ _ here

private theorem step (all : Tracks l out z σ) (hv : Threads l V vs) (hm : Published l V m)
    (hs : RPoolStep (Atomic.mach A) (σ, vs) m B c n) : Threads l V c.2 ∧ Published l V n := by
  cases hs
  all_goals
    have ok := all _ _ ‹σ.tree _ = _›
    generalize eq : Tree.node _ _ = t at ok
    cases ok
  all_goals first
    | exact (Tree.ret_ne_node _ _ _ eq.symm).elim
    | have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
  case base.contender.refl =>
    rename_i d hd arg κ b _ act
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    obtain ⟨_, op, mem, sub, _⟩ := act
    obtain ⟨_, loc, _⟩ := Atomic.cas_ne_none (op.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, t, e, read, cases⟩ := Atomic.cas_mem loc op mem sub
    have he := hm _ loc _ _ read.1
    rcases cases with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · exact ⟨hv.set _ ((hv _).sup he), hm⟩
    · have up (i : Thr A) : Bound l V (Atomic.casVw l (vs.view i) e t) :=
        ((hv i).sup he).sup (Bound.set (U := RA.View.zero) (fun _ _ => Nat.zero_le _) _)
      exact ⟨hv.set _ (up _), hm.add loc (up _) _ _ _⟩
  case base.unshare.refl =>
    rename_i w k sub arg κ b _ act
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    obtain ⟨_, op, mem, bound, _⟩ := act
    obtain ⟨_, loc, _⟩ := Atomic.unshare_ne_none (op.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, _, t, ht, read, _, _, _, _, rfl, rfl⟩ := Atomic.unshare_mem loc op mem bound
    have he := hm _ loc _ _ read.1
    exact ⟨hv.set _ (((hv _).sup he).set _), published_wr ((hv _).sup he) _ _ _⟩
  case base.free.refl =>
    rename_i w k sub arg κ b _ act
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    obtain ⟨_, op, mem, bound, _⟩ := act
    change (RAV.mach A).step ⟨Std.SEOpD16.free, (arg, _)⟩ m = _ at op
    obtain ⟨_, loc, _⟩ := RAV.free_ne_none (op.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, rfl, rfl⟩ := RAV.free_mem loc op mem bound
    change A at arg
    exact ⟨hv.set _ (hv _), fun _ e => by rw [FMap.val_erase_self] at e; cases e⟩
  case fork.fork.refl => exact ⟨hv.set _ (hv _), hm⟩
  case join.join.refl => exact ⟨(hv.set _ ((hv _).sup (hv _))).drop _, hm⟩

private theorem completed (run : RPoolExitsV (Atomic.mach A) c m B x U n)
    (stored : Stored l m z) (all : Tracks l out z c.1)
    (hv : Threads l V c.2) (hm : Published l V m) : Bound l V U := by
  induction run generalizing z with
  | done _ => exact hv _
  | step hs _ ih =>
    obtain ⟨_, stored', all', _⟩ := advance stored all hs
    obtain ⟨hv', hm'⟩ := step all hv hm hs
    exact ih stored' all' hv' hm'

theorem outside (support : HasSupp (race out l)) {t : ℕ} {ht : 0 < t}
    (run : RPoolExitsV (Atomic.mach A) (St.init (race out l), Views.init (V.set l t))
      (wr m l t ht (.num 0) V) B x U n) : ∀ a ≠ l, U.ts a ≤ V.ts a := by
  have init : Bound l V V := fun _ _ => le_rfl
  refine completed (out := out) (z := none) run ⟨t, ht, _, FMap.val_insert_self ..⟩ ?_ ?_ (published_wr init t ht _)
  · intro i u hu
    have hi := St.mem_threads.2 ⟨_, hu⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst i
    rw [St.tree_init_main support, Option.some.injEq] at hu
    exact hu ▸ Code.initial
  · rintro (i | _)
    · exact fun _ _ => Nat.zero_le _
    · exact init.set t

end SSA.CASWinners.Flip.Proofs
