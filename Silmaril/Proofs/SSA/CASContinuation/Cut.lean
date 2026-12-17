module

public import Silmaril.Proofs.SSA.CASContinuation.First
public import Silmaril.Proofs.SSA.CASContinuation.PrefixStep

/-! Cut a single actual run at the return of an isolated prefix, and
conversely splice in any tail. The prefix restriction acts on the tail. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice CASWinners
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {D B : Finset A} {K : Y → Code A X} {c : St A (Atomic.asig A) Y × Views A}
  {τ : CASChoice.Pool A X} {V : RA.View A} {y : Y} {m n : Mem A} {o : Event A X}

private theorem at_ret {t : Flip.Program A Y} {i : Thr A}
    (tr : (St.init (Tree.ret y)).tree i = some t) : Tree.ret y = t := by
  have hi := St.mem_threads.mpr ⟨_, tr⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  exact Option.some.inj ((St.tree_init_main (Tree.finSupp_ret y)).symm.trans tr)

theorem split (iso : Flip.Isolated c m) (h : Installed K c.1 τ) (hk : Captures D K)
    (run : May (τ, c.2) m o) (F : Finset A) :
    ∃ B y U n u, RPoolExitsV (Atomic.mach A) c m B y U n ∧ Disjoint B F ∧
      May (St.init (K y), Views.init U) n u ∧ o = hide B u := by
  induction iso generalizing τ o with
  | @ret V y m =>
    refine ⟨∅, y, V, m, o, .done (St.done_iff.mpr ⟨St.tree_init_main (Tree.finSupp_ret y),
      fun _ _ tr => .inl ⟨y, (at_ret tr).symm⟩⟩), Finset.disjoint_empty_left _, ?_, (hide_empty _).symm⟩
    rwa [h.finish] at run
  | @more σ v m heads en safe next ih =>
    have enabled := h.enabled heads en.choose_spec
    obtain ⟨C, d, p, z, step, fr, tail, eq⟩ :=
      may_next ⟨_, enabled⟩ (fun bad => safe (h.back_fault heads bad))
        (h.not_stuck heads en) (h.not_bot heads) run (F ∪ supp σ)
    obtain ⟨σ', s, h'⟩ := h.back_step hk heads step (fr.mono_right Finset.subset_union_right)
    obtain ⟨B, y, U, n, u, exit, fresh, thenRun, obs⟩ := ih C (σ', d.2) p s h' tail
    exact ⟨C ∪ B, y, U, n, u, .step s exit,
      Finset.disjoint_union_left.mpr ⟨fr.mono_right Finset.subset_union_left, fresh⟩,
      thenRun, by rw [eq, obs, hide_union]⟩

theorem splice (iso : Flip.Isolated c m) (h : Installed K c.1 τ) (hk : Captures D K)
    (run : RPoolExitsV (Atomic.mach A) c m B y V n) (F : Finset A) :
    ∃ C y' U n', RPoolExitsV (Atomic.mach A) c m C y' U n' ∧ Disjoint C F ∧
      Res.mk B (y, V, n) = Res.mk C (y', U, n') ∧
      ∀ u, May (St.init (K y'), Views.init U) n' u → May (τ, c.2) m (hide C u) := by
  induction iso generalizing τ B y V n with
  | @ret W x _ =>
    cases run with
    | done done =>
      have eq := Tree.ret_inj (at_ret (St.done_iff.mp done).1)
      subst y
      exact ⟨∅, x, W, _, .done done, Finset.disjoint_empty_left _, rfl,
        fun u q => by rw [h.finish, hide_empty]; exact q⟩
    | step hs _ =>
      cases hs <;> exact (Tree.ret_ne_node _ _ _ (at_ret ‹_›)).elim
  | @more σ v m heads en safe next ih =>
    obtain ⟨C, d, p, E, x, W, q, hs, fr, tail, eq⟩ :=
      exit_next Atomic.equivariant en run (F ∪ supp τ)
    obtain ⟨τ', s, h'⟩ := h.push_step hk heads hs (fr.mono_right Finset.subset_union_right)
    obtain ⟨B', y', U, n', exit, fresh, obs, replay⟩ := ih C d p hs h' tail
    refine ⟨C ∪ B', y', U, n', .step hs exit,
      Finset.disjoint_union_left.mpr ⟨fr.mono_right Finset.subset_union_left, fresh⟩, ?_, ?_⟩
    · exact eq.trans ((Res.nu_mk ..).symm.trans ((congrArg (Res.nu C) obs).trans (Res.nu_mk ..)))
    · intro u q
      rw [hide_union]
      exact may_step s (replay u q)

end SSA.CASContinuation.Proofs
