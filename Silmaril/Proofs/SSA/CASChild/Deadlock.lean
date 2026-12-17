module

public import Silmaril.SSA.CASTypedContext.Thms

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Sharpen ghost erasure on machines with no blocked base action.
Global quiescence then excludes both a ghost head and a bottom
thread. This argument needs no termination hypothesis. -/

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Type} [NomSepAlg A M] {MR : Machine A (S.withView A) M} {G : S.Kind → Prop}
  {σ τ : St A S X} {c d : St A S X × Views A} {m : M}

omit [Infinite A] in
private theorem off_no_ghost (off : ∀ i, ¬ σ.Enabled i) {i t} (tr : σ.tree i = some t) :
    ¬ Tree.IsOb (obAct A S G) t := by
  rintro ⟨⟨k, v⟩, κ, ghost, rfl⟩
  cases k with
  | inr _ => exact ghost
  | inl _ => exact off i ⟨_, tr, σ.enabledT_node Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩

omit [Infinite A] in
private theorem off_right (h : PErases G σ τ) (off : ∀ i, ¬ σ.Enabled i) : ∀ i, ¬ τ.Enabled i := by
  rintro i ⟨u, tu, ok⟩
  obtain ⟨t, tr, eq⟩ := h.left tu
  refine off i ⟨t, tr, (fun e => ok.1 (Tree.Erases.ended eq e)), ?_, ?_⟩
  · rintro a κ rfl
    obtain ⟨κ', e, _⟩ := eq.of_node (not_obAct_inr G .acquire a)
    rw [h.lk]
    exact ok.2.1 _ _ e
  · rintro a κ rfl wait
    obtain ⟨κ', e, _⟩ := eq.of_node (not_obAct_inr G .join a)
    obtain ⟨mode, _, tr, busy⟩ := St.joinWait_iff.mp wait
    obtain ⟨_, kid, er⟩ := h.right tr
    exact ok.2.2 _ _ e (St.joinWait_iff.mpr ⟨(h.mode _).symm.trans mode, _, kid,
      fun ended => busy (Tree.Erases.ended_left er (off_no_ghost off tr) ended)⟩)

variable (he : MR.Equivariant) (hg : RStutters MR G) (nb : ∀ a w, MR.step a w ≠ some ∅)
include he hg nb

private theorem dead_right (h : RErases G c d) (bad : RPoolDeadlocks9BA MR c m) :
    RPoolDeadlocks9BA MR d m := by
  obtain ⟨k, run⟩ := bad.deadlocksIn
  clear bad
  induction k generalizing c d m with
  | zero =>
    rcases run with ⟨nd, off⟩ | ⟨_, _, _, _, _, blocked⟩
    · have set : Settled G c.1 d.1 := fun _ _ _ tr _ _ => off_no_ghost off tr
      exact ⟨_, _, .refl .., .inl ⟨fun ⟨x, hx⟩ => nd ⟨x, h.1.done_left set hx⟩, off_right h.1 off⟩⟩
    · exact (nb _ _ blocked).elim
  | succ k ih =>
    obtain ⟨_, _, _, st, fr, tail⟩ := RPoolDeadlocksIn.avoid he run (supp (𝔸 := A) d)
    rw [supp_prod, Finset.disjoint_union_right] at fr
    rcases h.step_left hg st fr.1 fr.2 with ⟨_, rel, rfl, _⟩ | ⟨_, step, rel⟩
    · exact ih rel tail
    · obtain ⟨_, _, reach, stuck⟩ := ih rel tail
      exact ⟨_, _, .step step reach, stuck⟩

private theorem dead_left (h : RErases G c d) (nf : ¬ RPoolFaults MR c m)
    (bad : RPoolDeadlocks9BA MR d m) : RPoolDeadlocks9BA MR c m := by
  obtain ⟨k, run⟩ := bad.deadlocksIn
  clear bad
  induction k generalizing c d m with
  | zero =>
    obtain ⟨c', quiet, rel, set⟩ := h.settle hg nf
    have notbot : ∀ i, d.1.tree i ≠ some ⊥ := by
      rcases run with ⟨_, off⟩ | ⟨_, _, _, _, _, blocked⟩
      · exact fun i tr => off i ⟨_, tr, d.1.enabledT_bot⟩
      · exact (nb _ _ blocked).elim
    exact ⟨_, _, quiet.reaches, rel.stuck_left set notbot run⟩
  | succ k ih =>
    obtain ⟨c', quiet, rel, set⟩ := h.settle hg nf
    obtain ⟨_, _, _, st, fr, tail⟩ := RPoolDeadlocksIn.avoid he run (supp (𝔸 := A) c')
    rw [supp_prod, Finset.disjoint_union_right] at fr
    obtain ⟨_, step, next⟩ := rel.step_right set st fr.1 fr.2
    apply RPoolDeadlocks9BA.of_reaches quiet.reaches
    obtain ⟨_, _, reach, stuck⟩ := ih next
      (fun ⟨_, _, reach, fault⟩ => nf (quiet.faults ⟨_, _, .step step reach, fault⟩)) tail
    exact ⟨_, _, .step step reach, stuck⟩

theorem deadlocks_iff (h : RErases G c d) (nf : ¬ RPoolFaults MR c m) :
    RPoolDeadlocks9BA MR c m ↔ RPoolDeadlocks9BA MR d m :=
  ⟨dead_right he hg nb h, dead_left he hg nb h nf⟩

omit he hg nb

private theorem not_blocked (a : ((Atomic.gsigW A (Atomic.Counting.IFam A)).withView A).Act)
    (m : Mem A) : (machine A).step a m ≠ some ∅ := by
  obtain ⟨(k | k), v, V⟩ := a
  · exact Atomic.not_blocked ⟨k, (v, V)⟩ m
  · intro blocked
    obtain ⟨b, O, st, hit, _⟩ := Atomic.machW_rstutters.some (.inr k) v V m trivial
      (blocked.trans_ne (Option.some_ne_none _))
    rw [Option.some.inj (st.symm.trans blocked)] at hit
    exact hit

open Designated.Ref
variable {P : Pure A} {l : P.sig.LTy}

theorem erase_deadlocks (r : CTm P.threads [] .nil l .reg) (V : RA.View A) (n : Mem A)
    (safe : ¬ RPoolFaults (machine A) (St.init (Tree.forget (r.den .unit)), Views.init V) n) :
    RPoolDeadlocks9BA (machine A) (St.init (Tree.forget (r.den .unit)), Views.init V) n ↔
      RPoolDeadlocks9BA (Atomic.mach A) (CASTypedContext.physical P r V) n := by
  let τ := St.init (r.erased.tree P.threads (P.interp.cenv .nil .unit))
  have h : RErases P.interp.IsGhost (St.init (Tree.forget (r.den .unit)), Views.init V) (τ, Views.init V) :=
    ⟨CTm.perases_erased r .unit, Views.Same.refl _⟩
  have eq : Atomic.IsGhostW A (Atomic.Counting.IFam A) = P.interp.IsGhost := by
    funext k
    cases k <;> rfl
  have g : RStutters (machine A) P.interp.IsGhost := eq ▸ Atomic.machW_rstutters
  refine (deadlocks_iff Atomic.machW_equivariant g not_blocked h safe).trans ?_
  exact (Designated.ETm.prelab_den₀ (T := P.threads) r.erased _).deadlocks_iff
    ghostIncl_inj Atomic.machW_restrict_ghostIncl

end
end SSA.CASChild.Proofs
